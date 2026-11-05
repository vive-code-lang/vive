"""Finite raw-leaf replacement for the separately scripted R1 Reference gate.

This module executes no Source/Core client and computes no client expectation.
Only the seven explicitly supplied provider controls determine its leaf tape.
"""
from dataclasses import dataclass


MAX_ATTEMPTS = 6
MAX_BYTES = 3
WORD_LIMIT = 1 << 64
CONTROL_KEYS = frozenset((
    "bytes", "open_refused", "open_code", "read_error_at", "read_code",
    "close_refused", "close_code",
))
SIGNATURES = {
    "raw_open": "in handle?:word data?:word ok handle data err data",
    "raw_read": "in handle:word data?:word ok handle data err handle data",
    "raw_close": "in handle:word data?:word ok data err data",
}


@dataclass(frozen=True)
class Script:
    data: tuple[int, ...]
    open_refused: bool
    open_code: int
    read_error_at: int
    read_code: int
    close_refused: bool
    close_code: int


@dataclass(frozen=True)
class ReadStep:
    attempt_before: int
    cursor_before: int
    token_before: int
    attempt_after: int
    cursor_after: int
    token_after: int
    ok: bool
    data: int
    reason: str


def _integer(value, lower, upper, label):
    if type(value) is not int or not lower <= value <= upper:
        raise ValueError(f"{label} must be an integer in [{lower}, {upper}]")
    return value


def validate_script(controls):
    if type(controls) is not dict or controls.keys() != CONTROL_KEYS:
        raise ValueError("expected exactly the seven frozen provider controls")
    data = controls["bytes"]
    if type(data) is not list or len(data) > MAX_BYTES:
        raise ValueError("bytes must be a list of at most three bytes")
    data = tuple(_integer(value, 0, 255, "byte") for value in data)
    for key in ("open_refused", "close_refused"):
        if type(controls[key]) is not bool:
            raise ValueError(f"{key} must be a Boolean")
    codes = {key: _integer(controls[key], 0, WORD_LIMIT - 1, key)
             for key in ("open_code", "read_code", "close_code")}
    error_at = _integer(controls["read_error_at"], 0, MAX_ATTEMPTS, "read_error_at")
    return Script(data, controls["open_refused"], codes["open_code"], error_at,
                  codes["read_code"], controls["close_refused"], codes["close_code"])


def encode(attempt, cursor):
    """Logical private state, never a native FILE identity or allocation token."""
    _integer(attempt, 0, MAX_ATTEMPTS, "attempt")
    _integer(cursor, 0, MAX_BYTES, "cursor")
    if cursor > attempt:
        raise ValueError("cursor cannot exceed the number of read attempts")
    return attempt * 4 + cursor


def read_tape(controls):
    """Six bounded provider-local transitions; not an oracle for client answers."""
    script = validate_script(controls)
    if script.open_refused:
        return ()
    rows = []
    cursor = 0
    for attempt in range(1, MAX_ATTEMPTS + 1):
        before = cursor
        if attempt == script.read_error_at:
            ok, value, reason = False, script.read_code, "injected-refusal"
        elif cursor == len(script.data):
            ok, value, reason = False, 0, "eof"
        else:
            ok, value, reason = True, script.data[cursor], "byte"
            cursor += 1
        rows.append(ReadStep(attempt - 1, before, encode(attempt - 1, before),
                             attempt, cursor, encode(attempt, cursor),
                             ok, value, reason))
    return tuple(rows)


def _read_body(tape):
    lines = []
    for step in tape:
        label = f"adapter_next_{step.attempt_after}"
        lines.extend((f"eq handle {step.token_before} else {label}",
                      f"set handle {step.token_after}", f"set data {step.data}",
                      "return " + ("ok" if step.ok else "err"), f"{label}:"))
    # Invalid state and the seventh attempt are faults, never ordinary Err0.
    return "\n  ".join((*lines, "fault"))


def _close_body(script, tape):
    if script.open_refused:
        return "fault"
    # Any exact reachable prefix may be closed, including zero or six reads.
    states = (0, *(row.token_after for row in tape))
    lines = []
    for offset, token in enumerate(states):
        lines.extend((f"eq handle {token} -> adapter_close adapter_close_next_{offset}",
                      f"adapter_close_next_{offset}:"))
    lines.extend(("fault", "adapter_close:", "drop handle",
                  f"set data {script.close_code if script.close_refused else 0}",
                  "return " + ("err" if script.close_refused else "ok")))
    return "\n  ".join(lines)


def transform_provider(source, controls, *, family):
    """Replace exactly three foreign declarations, leaving all other bytes intact.

    family='vloop' covers Reader and Reader+scalar; family='vexit' covers M1's
    declaring dependency, not its importing owned/library.vive wrapper.
    Fresh calls do not mutate source or controls. Invalid inputs raise ValueError.
    """
    script = validate_script(controls)
    if type(source) is not str or not source or "\r" in source:
        raise ValueError("source must be nonempty LF-only text")
    if family not in ("vloop", "vexit"):
        raise ValueError("family must be vloop or vexit")
    tape = read_tape(controls)
    bodies = {
        "raw_open": (f"set data {script.open_code}\n  return err"
                     if script.open_refused else "set handle 0\n  set data 0\n  return ok"),
        "raw_read": _read_body(tape),
        "raw_close": _close_body(script, tape),
    }
    replacements = {}
    for name, signature in SIGNATURES.items():
        action = name.removeprefix("raw_")
        before = f"private foreign trusted nounwind proc {name} c {family}_{action} {signature}\n"
        if source.count(before) != 1:
            raise ValueError(f"expected one exact {family} declaration for {name}")
        # Reject same-named declarations of any other form before substituting.
        named = [line for line in source.splitlines()
                 if not line.lstrip().startswith("#") and
                 "proc" in line.split() and name in line.split()]
        if named != [before.rstrip("\n")]:
            raise ValueError(f"ambiguous or altered declaration for {name}")
        replacements[before] = f"private proc {name} {signature}\n  {bodies[name]}\nend\n"
    result = source
    for before, after in replacements.items():
        result = result.replace(before, after)
    return result
