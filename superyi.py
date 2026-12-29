"""SUPERYI interpreter and standalone application builder."""
from __future__ import annotations

import ast
import ctypes
import datetime
import difflib
import json
import math
import operator
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tkinter as tk
import urllib.parse
import urllib.request
import webbrowser
from scene3d import Scene
from branding import replace_icon
from window_icon import set_icon
from dataclasses import dataclass

if os.name == "nt":
    import winsound

FROZEN = getattr(sys, "frozen", False)
HOME = Path(sys.executable if FROZEN else __file__).resolve().parent
LOCAL = Path(os.environ.get("LOCALAPPDATA") or Path.home() / "AppData" / "Local") / "SUPERYI"
SYSTEM = Path("C:/SUPERYI")


class LanguageError(Exception):
    """A diagnostic with SUPERYI source coordinates."""


@dataclass(frozen=True)
class Token:
    kind: str
    value: str
    source: str
    row: int
    column: int

    def fail(self, message):
        raise LanguageError(f"{self.source}:{self.row}:{self.column}: {message}")


@dataclass(frozen=True)
class Node:
    op: str
    where: Token
    args: tuple = ()


WORDS = set("""библиотека пусть константа напиши если иначе_если иначе пока для от до в
стоп дальше функция вернуть класс объект попытка ошибка правда ложь ничего и или не шаг""".split())
TOKEN = re.compile(
    r"(?P<space>[ \t\r]+|//[^\n]*)|(?P<comment>/\*[\s\S]*?(?:\*/|\Z))|(?P<nl>\n)"
    r"|(?P<num>(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)"
    r"""|(?P<str>"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*')"""
    r"|(?P<id>[^\W\d]\w*)|(?P<op>==|!=|<=|>=|\*\*|[-+*/%]=|[{}()\[\],.:;+*/%<>=-])"
)
LIB_PATH = re.compile(r"""[^\s"'{};]+?\.supbib(?=\s|;|$|//|/\*)""", re.I)


def lex(text, source):
    text = text.removeprefix("\ufeff")
    pos, line, start = 0, 1, 0
    path_expected = False
    while pos < len(text):
        path = LIB_PATH.match(text, pos) if path_expected else None
        match = path or TOKEN.match(text, pos)
        if not match:
            Token("", "", source, line, pos - start + 1).fail(f"Недопустимый символ {text[pos]!r}")
        raw = match.group()
        kind = "path" if path else match.lastgroup
        token = Token(raw if kind == "op" or raw in WORDS else kind, raw, source, line, pos - start + 1)
        if kind == "comment" and not raw.endswith("*/"):
            token.fail("Комментарий не закрыт")
        if kind not in ("space", "comment"):
            yield token
            path_expected = raw == "библиотека"
        elif "\n" in raw:
            yield Token("nl", "\n", source, line, pos - start + 1)
        pos = match.end()
        if "\n" in raw:
            line += raw.count("\n")
            start = pos - len(raw) + raw.rindex("\n") + 1
    yield Token("end", "", source, line, pos - start + 1)


PRECEDENCE = {"или": 1, "и": 2, "==": 3, "!=": 3, "в": 3, "<": 4, ">": 4,
              "<=": 4, ">=": 4, "+": 5, "-": 5, "*": 6, "/": 6, "%": 6, "**": 8}
OPERATORS = {"+": operator.add, "-": operator.sub, "*": operator.mul, "/": operator.truediv,
             "%": operator.mod, "**": operator.pow, "<": operator.lt, ">": operator.gt,
             "<=": operator.le, ">=": operator.ge, "==": operator.eq, "!=": operator.ne,
             "в": lambda value, seq: value in seq}


class Parser:
    def __init__(self, text, source="<консоль>"):
        self.tokens = list(lex(text, source))
        self.index = 0
        self.imports = []
        self.loops = self.functions = 0

    @property
    def here(self):
        return self.tokens[self.index]

    def take(self, kind=None):
        t = self.here
        if kind and t.kind != kind:
            if t.kind == "end" and kind in ("}", ")", "]"):
                t.fail(f"Добавьте закрывающий знак {kind}")
            if kind == "id":
                t.fail("Здесь нужно имя. Начните его с буквы")
            t.fail(f"Ожидалось «{kind}», получено «{t.value or 'конец файла'}»")
        self.index += 1
        return t

    def accept(self, kind):
        if self.here.kind == kind:
            return self.take()
        return None

    def lines(self):
        while self.here.kind == "nl":
            self.take()

    def sequence(self, end, parse):
        items = []
        self.lines()
        while not self.accept(end):
            items.append(parse())
            self.lines()
            if self.accept(end):
                break
            self.take(",")
            self.lines()
        return items

    def expr(self, minimum=0):
        self.lines()
        t = self.take()
        k = t.kind
        if k == "num":
            value = float(t.value) if re.search("[.eE]", t.value) else int(t.value)
            left = Node("lit", t, (value,))
        elif k == "str":
            left = Node("string", t, (ast.literal_eval(t.value),))
        elif k in ("правда", "ложь", "ничего"):
            left = Node("lit", t, ({"правда": True, "ложь": False, "ничего": None}[k],))
        elif k == "id":
            left = Node("name", t, (t.value,))
            if t.value == "спроси" and self.here.kind == "str":
                left = Node("call", t, (left, [self.expr(9)]))
        elif k == "объект":
            name = self.take("id")
            self.take("(")
            left = Node("new", t, (Node("name", name, (name.value,)), self.sequence(")", self.expr)))
        elif k in ("не", "+", "-"):
            left = Node("unary", t, (k, self.expr(3 if k == "не" else 7)))
        elif k == "(":
            left = self.expr()
            self.lines()
            self.take(")")
        elif k == "[":
            left = Node("list", t, (self.sequence("]", self.expr),))
        elif k == "{":
            def pair():
                key = self.expr()
                self.take(":")
                return key, self.expr()
            left = Node("dict", t, (self.sequence("}", pair),))
        else:
            t.fail("Ожидалось выражение")
        while True:
            t = self.here
            if self.accept("("):
                left = Node("call", t, (left, self.sequence(")", self.expr)))
            elif self.accept("["):
                key = self.expr()
                self.take("]")
                left = Node("item", t, (left, key))
            elif self.accept("."):
                left = Node("field", t, (left, self.take("id").value))
            elif PRECEDENCE.get(t.kind, -1) >= minimum:
                self.take()
                right = self.expr(PRECEDENCE[t.kind] + (t.kind != "**"))
                left = Node("binary", t, (t.kind, left, right))
            else:
                return left

    def parse(self, nested=False, simple=False):
        result = []
        while True:
            self.lines()
            if self.accept(";"):
                continue
            if simple and self.here.value in ("конец", "иначе", "иначе_если", "ошибка"):
                return result
            if self.here.kind == "end" or nested and self.here.kind == "}":
                return result
            result.append(self.statement())
            if self.here.kind not in (";", "nl", "end", "}"):
                self.here.fail("Разделите команды переносом строки или знаком ;")

    def block(self, loop=False):
        if self.here.value == "то":
            self.take()
        newline = self.here.kind == "nl"
        self.lines()
        simple = not self.accept("{")
        if simple and not newline and self.here.kind != "end":
            self.here.fail("Начните команды блока с новой строки")
        self.loops += loop
        body = self.parse(True, simple)
        self.loops -= loop
        if not simple:
            self.take("}")
        elif self.here.value == "конец":
            self.take()
        elif self.here.kind not in ("иначе", "иначе_если", "ошибка"):
            self.here.fail("Добавьте строку «конец»")
        return body

    def branch(self, kind):
        if self.tokens[self.index - 1].value == "конец":
            return False
        saved = self.index
        self.lines()
        if self.accept(kind):
            return True
        self.index = saved
        return False

    def statement(self):
        t = self.here
        k = t.kind

        def node(*args):
            return Node(k, t, args)

        following = self.tokens[self.index + 1]
        if t.value == "играй" and following.kind in ("nl", "end", "{"):
            self.take()
            return Node("play", t, (self.block(True),))
        if t.value == "повтори" and following.kind in ("num", "id", "-"):
            self.take()
            count = self.expr()
            if self.here.value in ("раз", "раза"):
                self.take()
            return Node("repeat", t, (count, self.block(True)))
        if k == "id" and following.kind in ("str", "num", "id", "правда", "ложь", "ничего"):
            self.take()
            values = [self.expr()]
            while self.accept(","):
                values.append(self.expr())
            call = Node("call", t, (Node("name", t, (t.value,)), values))
            return Node("expr", t, (call,))
        if self.accept("библиотека"):
            path = self.take()
            if path.kind not in ("path", "str"):
                path.fail("Укажите файл .supbib")
            name = path.value.strip("\"'")
            if not name.lower().endswith(".supbib"):
                path.fail("Нужно расширение .supbib")
            self.imports.append((t, name))
            return node(name)
        if self.accept("пусть") or self.accept("константа"):
            name = self.take("id").value
            self.take("=")
            return node(name, self.expr())
        if self.accept("напиши"):
            if self.accept("("):
                return node(self.sequence(")", self.expr))
            values = [self.expr()]
            while self.accept(","):
                values.append(self.expr())
            return node(values)
        if self.accept("если"):
            branches = [(self.expr(), self.block())]
            while self.branch("иначе_если"):
                branches.append((self.expr(), self.block()))
            return node(branches, self.block() if self.branch("иначе") else [])
        if self.accept("пока"):
            return node(self.expr(), self.block(True))
        if self.accept("для"):
            name = self.take("id").value
            if self.accept("в"):
                return node(name, [self.expr()], self.block(True))
            self.take("от")
            bounds = [self.expr()]
            self.take("до")
            bounds.append(self.expr())
            if self.accept("шаг"):
                bounds.append(self.expr())
            return node(name, bounds, self.block(True))
        if self.accept("стоп") or self.accept("дальше"):
            if not self.loops:
                t.fail("Команда вне цикла")
            return node()
        if self.accept("вернуть"):
            if not self.functions:
                t.fail("Возврат вне функции")
            return node(None if self.here.kind in (";", "nl", "}", "end") else self.expr())
        if self.accept("функция"):
            name = self.take("id").value
            self.take("(")
            params = self.sequence(")", lambda: self.take("id").value)
            if len(set(params)) != len(params) or "это" in params:
                t.fail("Параметры должны быть уникальны, «это» зарезервировано")
            loops, self.loops = self.loops, 0
            self.functions += 1
            body = self.block()
            self.functions -= 1
            self.loops = loops
            return node(name, params, body)
        if self.accept("класс"):
            name = self.take("id").value
            methods = self.block()
            if any(m.op != "функция" for m in methods):
                t.fail("В классе определяются методы. Задайте поля в методе «создать»")
            return node(name, methods)
        if self.accept("попытка"):
            body = self.block()
            self.lines()
            self.take("ошибка")
            name = self.accept("id")
            return node(body, name.value if name else "причина", self.block())
        target = self.expr()
        if self.here.kind in ("=", "+=", "-=", "*=", "/=", "%="):
            if target.op not in ("name", "item", "field"):
                t.fail("Неверная цель присваивания")
            return Node("assign", t, (target, self.take().kind, self.expr()))
        return Node("expr", t, (target,))


def global_dirs():
    return [LOCAL / "libs", SYSTEM / "libs", HOME / "libs"]


class Project:
    """Resolve each import once. Frozen projects use only embedded source IDs."""

    def __init__(self, root, bundle=None):
        self.root = Path(root).resolve()
        self.bundle = bundle or {"files": {}, "edges": {}}
        self.sealed = bundle is not None
        self.units = {}
        self.paths = {}
        self.active = set()

    def load(self, path=None, key="0"):
        if key in self.units:
            return
        if self.sealed:
            source, text = self.bundle["files"][key]
        else:
            path = path.resolve()
            self.paths[path] = key
            source = str(path)
            text = path.read_text(encoding="utf-8")
            self.bundle["files"][key] = [path.name, text]
            self.bundle["edges"][key] = {}
        parser = Parser(text, source)
        self.units[key] = parser.parse()
        self.active.add(key)
        for token, name in parser.imports:
            if self.sealed:
                child = self.bundle["edges"][key][name]
                candidate = None
            else:
                candidate = self.find(name, path.parent, token)
                child = self.paths.get(candidate, str(len(self.paths) + 1))
                self.bundle["edges"][key][name] = child
            if child in self.active:
                token.fail(f"Циклическое подключение {name}")
            self.load(candidate, child)
        self.active.remove(key)

    def find(self, name, parent, token):
        for directory in [self.root, parent, *global_dirs()]:
            path = directory / name
            if path.is_file():
                return path.resolve()
        token.fail(f"Библиотека не найдена: {name}")


class Scope:
    def __init__(self, parent=None):
        self.parent = parent
        self.data = {}
        self.constants = set()

    def define(self, name, value, constant=False):
        if name in self.data:
            raise LanguageError(f"Имя «{name}» уже занято")
        self.data[name] = value
        if constant:
            self.constants.add(name)

    def find(self, name):
        scope = self
        while scope is not None:
            if name in scope.data:
                return scope
            scope = scope.parent

    def owner(self, name):
        scope = self.find(name)
        if scope:
            return scope
        known = set()
        current = self
        while current:
            known.update(current.data)
            current = current.parent
        matches = difflib.get_close_matches(name, known, n=1, cutoff=0.73)
        hint = f" Возможно, вы имели в виду «{matches[0]}»?" if matches else " Проверьте написание или задайте значение."
        raise LanguageError(f"Неизвестное имя «{name}».{hint}")

    def get(self, name):
        return self.owner(name).data[name]

    def set(self, name, value):
        scope = self.owner(name)
        if name in scope.constants:
            raise LanguageError(f"Нельзя изменить константу «{name}»")
        scope.data[name] = value


class Flow(BaseException):
    def __init__(self, action, value=None):
        self.action = action
        self.value = value


class Instance:
    def __init__(self, cls):
        self.cls = cls
        self.fields = {}

    def get(self, key):
        if key in self.fields:
            return self.fields[key]
        if key in self.cls.methods:
            return lambda *args: self.cls.methods[key](self, args)
        raise LanguageError(f"Неизвестное поле «{key}»")

    def __str__(self):
        return f"<объект {self.cls.name}>"


class Class:
    def __init__(self, name, methods):
        self.name = name
        self.methods = methods

    def __call__(self, *args):
        instance = Instance(self)
        if "создать" in self.methods:
            self.methods["создать"](instance, args)
        elif args:
            raise LanguageError("У класса нет конструктора")
        return instance


def show(value, seen=None):
    if value is None:
        return "ничего"
    if isinstance(value, bool):
        return "правда" if value else "ложь"
    if isinstance(value, (list, dict)):
        seen = seen or set()
        if id(value) in seen:
            return "<цикл>"
        seen = seen | {id(value)}
        if isinstance(value, list):
            return "[" + ", ".join(show(v, seen) for v in value) + "]"
        return "{" + ", ".join(show(k, seen) + ": " + show(v, seen) for k, v in value.items()) + "}"
    if isinstance(value, Class):
        return f"<класс {value.name}>"
    return "<функция>" if callable(value) else str(value)


def type_name(value):
    return {int: "целое", float: "дробное", bool: "логическое", str: "строка", list: "список",
            dict: "словарь", type(None): "ничего", Instance: "объект", Class: "класс"}.get(type(value), "функция")


def inclusive(start, stop, step=None):
    if step is None:
        step = 1 if stop >= start else -1
    return range(start, stop + (1 if step > 0 else -1), step)


INTERPOLATE = re.compile(r"\{\{|\}\}|\{([^\W\d]\w*(?:\.[^\W\d]\w*)*)\}")


def field(value, key):
    return value.get(key) if isinstance(value, Instance) else value[key]


class Runtime:
    def __init__(self, project, args=()):
        self.project = project
        self.loaded = set()
        self.unit = "0"
        self.window = Window()
        self.window.custom_icon = project.bundle.get("window_icon")
        builtins = Scope()
        for name, fn in standard(project.root, self.window, args).items():
            builtins.define(name, fn, True)
        self.scope = Scope(builtins)

    def run(self, key="0"):
        if key in self.loaded:
            return
        old = self.unit
        self.unit = key
        self.loaded.add(key)
        try:
            self.block(self.project.units[key], self.scope)
        except BaseException:
            self.loaded.remove(key)
            raise
        finally:
            self.unit = old

    def function(self, node, closure):
        name, params, body = node.args
        unit = self.unit

        def invoke(instance, values):
            if len(values) != len(params):
                raise LanguageError(f"{name}: ожидалось аргументов {len(params)}, получено {len(values)}")
            local = Scope(closure)
            if instance is not None:
                local.define("это", instance, True)
            for param, value in zip(params, values):
                local.define(param, value)
            old, self.unit = self.unit, unit
            try:
                self.block(body, local)
            except Flow as signal:
                if signal.action == "вернуть":
                    return signal.value
                raise
            finally:
                self.unit = old
        return invoke

    def block(self, statements, scope):
        for stmt in statements:
            self.eval(stmt, scope)

    def eval(self, node, scope):
        try:
            return self.execute(node, scope)
        except LanguageError as exc:
            if getattr(exc, "located", False):
                raise
            message = str(exc)
        except Exception as exc:
            if isinstance(exc, ZeroDivisionError):
                message = "На ноль делить нельзя"
            elif isinstance(exc, IndexError):
                message = "Такого номера нет. Первый элемент имеет номер 0"
            elif isinstance(exc, KeyError):
                message = f"Нет поля или ключа {exc}"
            elif isinstance(exc, TypeError):
                message = "Проверьте количество и тип значений в этой команде"
            elif isinstance(exc, FileNotFoundError):
                message = f"Не найден файл {exc.filename}"
            else:
                message = str(exc) or "Не удалось выполнить команду"
        t = node.where
        error = LanguageError(f"{t.source}:{t.row}:{t.column}: {message}")
        error.located = True
        raise error

    def execute(self, node, scope):
        op, a = node.op, node.args

        def ev(n):
            return self.eval(n, scope)

        if op == "lit":
            return a[0]
        if op == "string":
            def replace(match):
                if not match[1]:
                    return match[0][0]
                name, *keys = match[1].split(".")
                value = scope.get(name)
                for key in keys:
                    value = field(value, key)
                return show(value)
            return INTERPOLATE.sub(replace, a[0])
        if op == "name":
            return scope.get(a[0])
        if op == "list":
            return [ev(n) for n in a[0]]
        if op == "dict":
            return {ev(k): ev(v) for k, v in a[0]}
        if op in ("call", "new"):
            fn = ev(a[0])
            if op == "new" and not isinstance(fn, Class):
                raise LanguageError("Ожидался класс")
            if not callable(fn):
                raise LanguageError("Ожидалась функция")
            return fn(*(ev(arg) for arg in a[1]))
        if op == "item":
            return ev(a[0])[ev(a[1])]
        if op == "field":
            return field(ev(a[0]), a[1])
        if op == "unary":
            return {"не": operator.not_, "-": operator.neg, "+": operator.pos}[a[0]](ev(a[1]))
        if op == "binary":
            sign, left, right = a
            value = ev(left)
            if sign == "и":
                return value and ev(right)
            if sign == "или":
                return value or ev(right)
            return OPERATORS[sign](value, ev(right))
        if op == "expr":
            return ev(a[0])
        if op in ("пусть", "константа"):
            scope.define(a[0], ev(a[1]), op == "константа")
        elif op == "assign":
            target, sign, expr = a
            if target.op == "name":
                key = target.args[0]
                found = scope.find(key)
                if sign == "=" and (found is None or found.parent is None):
                    scope.define(key, ev(expr))
                    return
                get, put = scope.get, scope.set
            else:
                obj = ev(target.args[0])
                key = ev(target.args[1]) if target.op == "item" else target.args[1]
                if isinstance(obj, Instance):
                    obj = obj.fields
                get, put = obj.__getitem__, obj.__setitem__
            put(key, ev(expr) if sign == "=" else OPERATORS[sign[0]](get(key), ev(expr)))
        elif op == "напиши":
            print(*(show(ev(n)) for n in a[0]))
        elif op == "если":
            for test, body in a[0]:
                if ev(test):
                    self.block(body, Scope(scope))
                    break
            else:
                self.block(a[1], Scope(scope))
        elif op in ("play", "repeat"):
            playing = op == "play"
            if playing and self.window.canvas is None:
                raise LanguageError("Сначала откройте окно командой мир() или окно(800, 500)")
            items = iter(lambda: self.window.canvas is not None, False) if playing else range(ev(a[0]))
            elapsed = 1 / 60
            for item in items:
                local = Scope(scope)
                local.define("секунды" if playing else "номер", elapsed if playing else item + 1)
                try:
                    self.block(a[-1], local)
                except Flow as signal:
                    if signal.action == "стоп":
                        break
                    if signal.action != "дальше":
                        raise
                if playing and self.window.canvas is not None:
                    elapsed = min(0.05, self.window.frame())
        elif op in ("пока", "для"):
            if op == "для":
                values = [ev(n) for n in a[1]]
                items = values[0] if len(values) == 1 else inclusive(*values)
            else:
                items = iter(lambda: bool(ev(a[0])), False)
            for item in items:
                local = Scope(scope)
                if op == "для":
                    local.define(a[0], item)
                try:
                    self.block(a[-1], local)
                except Flow as signal:
                    if signal.action == "стоп":
                        break
                    if signal.action != "дальше":
                        raise
        elif op in ("стоп", "дальше", "вернуть"):
            raise Flow(op, ev(a[0]) if a and a[0] else None)
        elif op == "функция":
            fn = self.function(node, scope)
            scope.define(a[0], lambda *values: fn(None, values), True)
        elif op == "класс":
            methods = {m.args[0]: self.function(m, scope) for m in a[1]}
            if len(methods) != len(a[1]):
                raise LanguageError("Метод определён дважды")
            scope.define(a[0], Class(a[0], methods), True)
        elif op == "попытка":
            try:
                self.block(a[0], Scope(scope))
            except LanguageError as exc:
                local = Scope(scope)
                local.define(a[1], str(exc))
                self.block(a[2], local)
        elif op == "библиотека":
            self.run(self.project.bundle["edges"][self.unit][a[0]])
        else:
            raise LanguageError(f"Неизвестная операция {op}")


class Window:
    def __init__(self):
        self.custom_icon = None
        self.scene = Scene(self)
        self.root = self.canvas = None
        self.keys = set()
        self.pressed = set()
        self.buttons = set()
        self.images = {}
        self.x = self.y = 0
        self.last = time.perf_counter()

    def desktop(self):
        if self.root is None:
            self.root = tk.Tk()
            self.root.withdraw()
            set_icon(self.root, self.custom_icon)
            self.root.protocol("WM_DELETE_WINDOW", self.close)
        return self.root

    def open(self, width, height, title="SUPERYI", color="#101629", *, surface=tk.Canvas):
        self.close()
        root = self.desktop()
        root.title(title)
        root.resizable(False, False)
        self.canvas = surface(root, width=width, height=height, bg=color, highlightthickness=0)
        self.canvas.pack()
        root.bind("<KeyPress>", self.key_down)
        root.bind("<KeyRelease>", lambda e: self.keys.discard(e.keysym.lower()))
        root.bind("<FocusOut>", lambda e: self.reset())
        root.bind("<Motion>", self.motion)
        root.bind("<ButtonPress>", lambda e: self.buttons.add(e.num))
        root.bind("<ButtonRelease>", lambda e: self.buttons.discard(e.num))
        root.deiconify()
        self.canvas.focus_set()
        root.update()
        self.last = time.perf_counter()

    def motion(self, event):
        self.x, self.y = event.x, event.y

    def reset(self):
        self.keys.clear()
        self.buttons.clear()
        self.pressed.clear()

    def key_down(self, event):
        key = event.keysym.lower()
        if key not in self.keys:
            self.pressed.add(key)
        self.keys.add(key)

    def key(self, value, once=False):
        key = {"влево": "left", "вправо": "right", "вверх": "up", "вниз": "down",
               "пробел": "space", "выход": "escape", "ввод": "return"}.get(value.lower(), value.lower())
        return key in (self.pressed if once else self.keys)

    def close(self):
        self.scene.close()
        if self.root is not None:
            self.root.destroy()
        self.root = self.canvas = None
        self.images.clear()
        self.reset()

    def frame(self, fps=60):
        if fps <= 0:
            raise ValueError("Частота должна быть положительной")
        self.scene.render()
        self.pressed.clear()
        deadline = self.last + 1 / fps
        while self.canvas is not None:
            self.root.update()
            left = deadline - time.perf_counter()
            if left <= 0:
                break
            time.sleep(min(left, 0.008))
        now = time.perf_counter()
        delta, self.last = now - self.last, now
        self.scene.step(min(delta, 0.05))
        return delta

    def clear(self, color=None):
        self.canvas.delete("all")
        if color:
            self.canvas.configure(bg=color)

    def rect(self, x, y, w, h, color, outline=""):
        return self.canvas.create_rectangle(x, y, x+w, y+h, fill=color, outline=outline)

    def oval(self, x, y, w, h, color):
        return self.canvas.create_oval(x, y, x+w, y+h, fill=color, outline="")

    def label(self, x, y, text, color="white", size=16, anchor="nw"):
        return self.canvas.create_text(x, y, text=show(text), fill=color,
                                       font=("Segoe UI", -int(size), "bold"), anchor=anchor)

    def picture(self, path, x, y):
        if path not in self.images:
            self.images[path] = tk.PhotoImage(master=self.root, file=str(path))
        return self.canvas.create_image(x, y, image=self.images[path], anchor="nw")

    def copy(self, value):
        root = self.desktop()
        root.clipboard_clear()
        root.clipboard_append(show(value))
        root.update_idletasks()


def fetch(url, data=None, headers=None, timeout=15):
    if urllib.parse.urlsplit(url).scheme not in ("http", "https"):
        raise ValueError("Требуется адрес HTTP или HTTPS")
    headers = dict(headers or {})
    if isinstance(data, (dict, list)):
        headers.setdefault("Content-Type", "application/json; charset=utf-8")
        data = encode(data)
    req = urllib.request.Request(url, None if data is None else data.encode("utf-8"), headers)
    with urllib.request.urlopen(req, timeout=timeout) as response:
        return response.read().decode("utf-8")


def encode(value):
    return json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False)


def save(path, text, mode="w"):
    with path.open(mode, encoding="utf-8") as handle:
        handle.write(text)


def command(args, cwd, timeout=30):
    if not isinstance(args, list) or not args:
        raise ValueError("Укажите программу и аргументы списком")
    result = subprocess.run(args, cwd=cwd, capture_output=True, timeout=timeout,
                            encoding="utf-8", errors="replace", shell=False)
    return {"код": result.returncode, "вывод": result.stdout, "ошибки": result.stderr}


def fail(message):
    raise LanguageError(show(message))


def sound(name="звезда"):
    aliases = {"звезда": "SystemAsterisk", "вопрос": "SystemQuestion",
               "ошибка": "SystemHand", "сигнал": "SystemDefault"}
    winsound.PlaySound(aliases.get(name, name), winsound.SND_ALIAS | winsound.SND_ASYNC)


def intersects(x, y, w, h, a, b, c, d):
    return x < a+c and a < x+w and y < b+d and b < y+h


def standard(root, win, args):
    def path(name):
        return root / name

    def wav(name, loop=False):
        flags = winsound.SND_FILENAME | winsound.SND_ASYNC
        winsound.PlaySound(str(path(name)), flags | (winsound.SND_LOOP if loop else 0))

    def data_dir():
        LOCAL.mkdir(parents=True, exist_ok=True)
        return str(LOCAL)

    return {
        **win.scene.commands(root),
        "скажи": lambda *values: print(*(show(v) for v in values)),
        "спроси": lambda prompt="": input(show(prompt)),
        "да": True, "нет": False,
        "ввод": lambda prompt="": input(show(prompt)),
        "тип": type_name,
        "целое": int,
        "дробное": float,
        "строка": show,
        "логическое": bool,
        "символ": chr,
        "код": ord,
        "вызвать_ошибку": fail,
        "верх": str.upper,
        "низ": str.lower,
        "обрезать": str.strip,
        "заменить": str.replace,
        "разделить": str.split,
        "соединить": lambda sep, items: sep.join(map(show, items)),
        "найти": str.find,
        "начинается": str.startswith,
        "заканчивается": str.endswith,
        "повторить": operator.mul,
        "длина": len,
        "список": list,
        "словарь": dict,
        "диапазон": lambda *v: list(inclusive(*v)),
        "срез": lambda seq, start, end=None, step=1: seq[start:end:step],
        "добавить": list.append,
        "расширить": list.extend,
        "вставить": list.insert,
        "извлечь": lambda seq, index=-1: seq.pop(index),
        "удалить": list.remove,
        "позиция": list.index,
        "количество": lambda seq, value: seq.count(value),
        "сортировать": lambda seq, reverse=False: sorted(seq, reverse=reverse),
        "обратить": lambda seq: seq[::-1],
        "сумма": sum,
        "все": all,
        "любой": any,
        "ключи": lambda d: list(d.keys()),
        "значения": lambda d: list(d.values()),
        "получить": dict.get,
        "убрать_ключ": dict.pop,
        "очистить": lambda seq: seq.clear(),
        "пи": lambda: math.pi,
        "модуль": abs,
        "минимум": min,
        "максимум": max,
        "округлить": round,
        "вниз": math.floor,
        "вверх": math.ceil,
        "корень": math.sqrt,
        "степень": pow,
        "логарифм": math.log,
        "синус": math.sin,
        "косинус": math.cos,
        "тангенс": math.tan,
        "угол": math.atan2,
        "радианы": math.radians,
        "градусы": math.degrees,
        "расстояние": lambda x, y, a, b: math.hypot(a-x, b-y),
        "ограничить": lambda n, low, high: max(low, min(n, high)),
        "случайное": random.randint,
        "случайное_число": random.uniform,
        "выбрать": random.choice,
        "перемешать": random.shuffle,
        "зерно": random.seed,
        "время": time.time,
        "таймер": time.perf_counter,
        "ждать": time.sleep,
        "дата": lambda fmt="%Y-%m-%d %H:%M:%S": datetime.datetime.now().strftime(fmt),
        "каталог": lambda: str(root),
        "папка_данных": data_dir,
        "путь": lambda *parts: str(Path(*parts)),
        "имя_файла": lambda p: Path(p).name,
        "существует": lambda p: path(p).exists(),
        "это_файл": lambda p: path(p).is_file(),
        "это_папка": lambda p: path(p).is_dir(),
        "создать_папку": lambda p: path(p).mkdir(parents=True, exist_ok=True),
        "содержимое": lambda p=".": sorted(os.listdir(path(p))),
        "читать": lambda p: path(p).read_text(encoding="utf-8"),
        "записать": lambda p, text: save(path(p), show(text)),
        "дописать": lambda p, text: save(path(p), show(text), "a"),
        "копировать": lambda a, b: str(shutil.copy2(path(a), path(b))),
        "переместить": lambda a, b: str(shutil.move(str(path(a)), str(path(b)))),
        "удалить_файл": lambda p: path(p).unlink(),
        "удалить_папку": lambda p: path(p).rmdir(),
        "в_джсон": encode,
        "из_джсон": json.loads,
        "читать_джсон": lambda p: json.loads(path(p).read_text(encoding="utf-8")),
        "записать_джсон": lambda p, v: save(path(p), encode(v)),
        "аргументы": lambda: list(args),
        "система": lambda: sys.platform,
        "окружение": os.getenv,
        "буфер_записать": win.copy,
        "буфер_читать": lambda: win.desktop().clipboard_get(),
        "сообщение": lambda text, title="SUPERYI": ctypes.windll.user32.MessageBoxW(None, show(text), title, 0),
        "команда": lambda argv, timeout=30: command(argv, root, timeout),
        "браузер": webbrowser.open,
        "кодировать_адрес": urllib.parse.quote,
        "запрос_получить": lambda url, headers=None, timeout=15: fetch(url, None, headers, timeout),
        "запрос_отправить": lambda url, data, headers=None, timeout=15: fetch(url, data, headers, timeout),
        "окно": win.open,
        "открыто": lambda: win.canvas is not None,
        "закрыть": win.close,
        "кадр": win.frame,
        "очистить_экран": win.clear,
        "прямоугольник": win.rect,
        "овал": win.oval,
        "круг": lambda x, y, r, color: win.oval(x-r, y-r, 2*r, 2*r, color),
        "линия": lambda x, y, a, b, color, width=1: win.canvas.create_line(x, y, a, b, fill=color, width=width),
        "многоугольник": lambda points, color: win.canvas.create_polygon(*points, fill=color),
        "текст": win.label,
        "картинка": lambda name, x, y: win.picture(path(name), x, y),
        "клавиша": win.key,
        "нажата": lambda key: win.key(key, True),
        "мышь_икс": lambda: win.x,
        "мышь_игрек": lambda: win.y,
        "кнопка_мыши": lambda button=1: button in win.buttons,
        "столкновение": intersects,
        "столкновение_кругов": lambda x, y, r, a, b, s: math.hypot(x-a, y-b) <= r+s,
        "звук": sound,
        "сигнал": winsound.Beep if os.name == "nt" else lambda f, ms: fail("Требуется Windows"),
        "играть": wav,
        "тишина": lambda: winsound.PlaySound(None, 0),
    }


PACKAGE_MAGIC = b"SUPERYI_PKG_V1\x00\x00"
SIZE_BYTES = 8


def read_package(executable):
    with executable.open("rb") as stream:
        length = stream.seek(0, os.SEEK_END)
        if length < len(PACKAGE_MAGIC):
            return None
        stream.seek(-len(PACKAGE_MAGIC), os.SEEK_END)
        if stream.read() != PACKAGE_MAGIC:
            return None
        end = length - len(PACKAGE_MAGIC) - SIZE_BYTES
        if end <= 0:
            raise LanguageError("Обрезан заголовок пакета SUPERYI")
        stream.seek(end)
        size = int.from_bytes(stream.read(SIZE_BYTES), "little")
        if not 0 < size < end:
            raise LanguageError("Неверный размер пакета SUPERYI")
        stream.seek(end - size)
        bundle = json.loads(stream.read(size).decode("utf-8"))
    if (not isinstance(bundle, dict) or not isinstance(bundle.get("files"), dict)
            or "0" not in bundle["files"] or not isinstance(bundle.get("edges"), dict)):
        raise LanguageError("Повреждён пакет SUPERYI")
    return bundle


def build(script, icon=None):
    script = script.resolve()
    project = Project(script.parent)
    project.load(script)
    output = script.with_suffix(".exe")
    if FROZEN:
        engine = Path(sys.executable).resolve()
    else:
        # A stock python.exe cannot start a SUPERYI overlay.
        engine = HOME / "superyi.exe"
        if not engine.is_file():
            engine = HOME / "dist" / "superyi.exe"
        if not engine.is_file():
            raise LanguageError("Для сборки из исходников нужен готовый superyi.exe рядом с superyi.py или в dist")
    if (script.stem.casefold() in ("superyi", "download_superyi")
            or output.exists() and output.samefile(engine)):
        raise LanguageError("Выберите другое имя, чтобы не заменить интерпретатор или установщик")
    # Publish only after the entire overlay is written and the file is closed.
    with tempfile.NamedTemporaryFile(dir=script.parent, delete=False) as handle:
        staging = Path(handle.name)
    try:
        shutil.copyfile(engine, staging)
        if icon is not None:
            project.bundle["window_icon"] = replace_icon(staging, icon)
        payload = json.dumps(project.bundle, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        with staging.open("ab") as stream:
            stream.write(payload)
            stream.write(len(payload).to_bytes(SIZE_BYTES, "little"))
            stream.write(PACKAGE_MAGIC)
        os.replace(staging, output)
    finally:
        staging.unlink(missing_ok=True)
    print("Готово:", output)


def run_script(script, args, bundle=None):
    project = Project(script.parent, bundle)
    project.load(script)
    runtime = Runtime(project, args)
    try:
        runtime.run()
    finally:
        runtime.window.close()


def repl():
    project = Project(Path.cwd())
    runtime = Runtime(project)
    print('SUPERYI 2.0  •  Попробуйте  скажи "Привет!"  •  помощь  •  выход')
    lines = []
    try:
        while True:
            try:
                line = input("… " if lines else ">>> ")
                if not lines:
                    if line.strip() == "выход":
                        return
                    if line.strip() == "помощь":
                        print('Введите строки по очереди\n\nимя = спроси "Как вас зовут? "\n'
                              'повтори 3 раза\n    скажи "Привет, {имя}!"\nконец\n\n'
                              'справка — все команды   •   выход — закрыть консоль\n'
                              'Первая игра — в начале учебника SUPERYI на рабочем столе.')
                        continue
                    if line.strip() == "справка":
                        print(", ".join(sorted(runtime.scope.parent.data)))
                        continue
                lines.append(line)
                text = "\n".join(lines)
                try:
                    parser = Parser(text)
                except LanguageError as exc:
                    if str(exc).endswith("Комментарий не закрыт"):
                        continue
                    raise
                balance = sum((t.kind in ("{", "(", "[")) - (t.kind in ("}", ")", "]"))
                              for t in parser.tokens)
                if balance > 0:
                    continue
                try:
                    statements = parser.parse()
                except LanguageError as exc:
                    if str(exc).endswith("Добавьте строку «конец»"):
                        continue
                    raise
                project.bundle["edges"].setdefault("0", {})
                for token, name in parser.imports:
                    path = project.find(name, project.root, token)
                    key = project.paths.get(path, str(len(project.paths) + 1))
                    project.load(path, key)
                    project.bundle["edges"]["0"][name] = key
                for stmt in statements:
                    result = runtime.eval(stmt, runtime.scope)
                    if result is not None:
                        print(show(result))
            except EOFError:
                return
            except KeyboardInterrupt:
                print("\nВвод прерван")
            except Exception as exc:
                for key in project.active:
                    project.units.pop(key, None)
                project.active.clear()
                print("Ошибка:", exc, file=sys.stderr)
            lines.clear()
    finally:
        runtime.window.close()


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    pause = True
    for stream in (sys.stdin, sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    try:
        bundle = read_package(Path(sys.executable)) if FROZEN else None
        pause = bundle is not None or bool(argv and argv[0] not in ("build", "собрать"))
        if bundle is not None:
            run_script(Path(sys.executable).resolve(), argv, bundle)
        elif not argv:
            repl()
        else:
            building = argv[0] in ("build", "собрать")
            icon = None
            if building and len(argv) == 4 and argv[2] in ("--icon", "--иконка"):
                icon = Path(argv[3]).resolve()
                if not icon.is_file() or icon.suffix.lower() not in (".png", ".ico"):
                    raise LanguageError("Выберите существующий значок PNG или ICO")
            elif building and len(argv) != 2:
                raise LanguageError("Пример сборки — superyi собрать игра.supyi --иконка значок.png")
            script = Path(argv[int(building)]).resolve()
            if script.suffix.lower() != ".supyi" or not script.is_file():
                raise LanguageError(f"Укажите существующий файл .supyi: {script}")
            if building:
                build(script, icon)
            else:
                run_script(script, argv[1:])
        return 0
    except KeyboardInterrupt:
        print("\nПрограмма остановлена", file=sys.stderr)
        return 130
    except Exception as exc:
        print("Ошибка:", exc, file=sys.stderr)
        return 1
    finally:
        if pause and sys.stdin and sys.stdin.isatty():
            try:
                input("\nНажмите Enter для выхода…")
            except (EOFError, KeyboardInterrupt):
                print()


if __name__ == "__main__":
    sys.exit(main())
