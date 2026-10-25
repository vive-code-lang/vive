"""Execute a Lean-exported Socket/Language image and compare its observations on Linux."""

import errno
import json
import socket
import sys
from dataclasses import dataclass, replace


@dataclass
class Local:
    owned: int = 3
    todo: bytes = b""
    input: bytes = b""
    status: str = "ok"


@dataclass
class Active:
    proc: int
    pc: int
    local: Local


@dataclass
class Returned:
    result: bool
    local: Local


@dataclass
class Joining:
    proc: int
    yes: int
    no: int
    left: "Machine"
    right: "Machine"


Machine = Active | Returned | Joining


def control(machine):
    if isinstance(machine, Active):
        return ["active", machine.proc, machine.pc]
    if isinstance(machine, Returned):
        return ["returned", machine.result]
    return ["fork", control(machine.left), control(machine.right)]


class Pair:
    def __init__(self, sockets):
        self.sockets = sockets
        self.sent = [bytearray(), bytearray()]
        self.received = [bytearray(), bytearray()]
        self.closed = [0, 0]
        self.fin = [False, False]
        self.calls = []

    def checkpoint(self, machine):
        return {
            "control": control(machine),
            "sent": [list(buf) for buf in self.sent],
            "received": [list(buf) for buf in self.received],
            "closed": self.closed.copy(),
            "fin": self.fin.copy(),
        }

    def op(self, name, arg, x, grant, event):
        match name:
            case "prepare":
                x.todo = bytes(arg)
                return True
            case "reply":
                x.todo = x.input
                return True
            case "more":
                return bool(x.todo)
            case "wasEOF":
                return x.status == "eof"
            case "equalsInput":
                return x.input == bytes(arg)

        side = arg[0] if name == "recv" else arg
        sock = self.sockets[side]
        if not (x.owned & (1 << side)) or sock.fileno() < 0:
            raise ValueError(f"{name} used an unowned or closed descriptor {side}")
        call = {"op": name, "side": side}
        self.calls.append(call)
        if event == "cancel" and name != "close":
            call["out"] = x.status = "canceled"
            return False
        try:
            if name == "send":
                payload = x.todo[:grant]
                call["requested"] = len(payload)
                n = sock.send(payload, socket.MSG_NOSIGNAL)
                call["out"] = n
                if grant == 0:
                    return None
                self.sent[side].extend(x.todo[:n])
                x.todo = x.todo[n:]
            elif name == "recv":
                limit = arg[1]
                call["requested"] = limit
                data = sock.recv(limit, socket.MSG_PEEK if grant == 0 else 0)
                call["out"] = len(data)
                if not data:
                    x.status = "eof"
                    return False
                if grant == 0:
                    return None
                if len(data) > grant:
                    raise ValueError(f"native receive exceeded the image turn's grant {grant}")
                self.received[1 - side].extend(data)
                x.input += data
            elif name == "shutdownWrite":
                sock.shutdown(socket.SHUT_WR)
                self.fin[side] = True
                call["out"] = 0
            elif name == "close":
                # An issued close consumes the handle even on its diagnostic arm.
                x.owned &= ~(1 << side)
                self.closed[side] += 1
                self.fin[side] = True
                sock.close()
                call["out"] = 0
                if event == "cancel":
                    x.status = "ioError"
                    return False
            else:
                raise ValueError(f"unknown socket operation {name}")
        except OSError as error:
            call["out"] = errno.errorcode.get(error.errno, error.errno)
            if name != "close" and error.errno in (errno.EAGAIN, errno.EWOULDBLOCK, errno.EINTR):
                return None
            if error.errno == errno.EBADF:
                raise
            x.status = "brokenPipe" if error.errno == errno.EPIPE else "ioError"
            return False
        x.status = "ok"
        return True


def step(pair, image, machine, path, grant, event):
    if isinstance(machine, Returned):
        return machine
    if isinstance(machine, Joining):
        l, r = machine.left, machine.right
        if isinstance(l, Returned) and isinstance(r, Returned):
            merged = replace(r.local, owned=l.local.owned | r.local.owned)
            return Active(machine.proc, machine.yes if l.result and r.result else machine.no, merged)
        if path == 1:
            machine.right = step(pair, image, r, -1, grant, event)
        else:
            machine.left = step(pair, image, l, -1, grant, event)
        return machine

    op, arg, yes, no = image[machine.proc][machine.pc]
    x = machine.local
    if op == "ret":
        return Returned(arg, x)
    if op == "fork":
        tx, rx, l, r = arg
        mask = int(tx) | (int(rx) << 1)
        return Joining(machine.proc, yes, no, Active(l, 0, replace(x, owned=x.owned & mask)),
                       Active(r, 0, replace(x, owned=x.owned & ~mask)))
    branch = pair.op(op, arg, x, grant, event)
    if branch is not None:
        machine.pc = yes if branch else no
    return machine


def run(case):
    left, right = socket.socketpair(socket.AF_UNIX, socket.SOCK_STREAM)
    with left, right:
        left.setblocking(False)
        right.setblocking(False)
        pair = Pair((left, right))
        machine = Active(0, 0, Local())
        for i, (turn, expected) in enumerate(zip(case["turns"], case["checkpoints"], strict=True), 1):
            path, grant, event = turn
            if path not in (-1, 0, 1) or grant < 0 or event not in ("ready", "cancel"):
                raise ValueError(f"unsupported turn {(path, grant, event)}")
            machine = step(pair, case["image"], machine, path, grant, event)
            observed = pair.checkpoint(machine)
            if observed != expected:
                raise ValueError(f"{case['name']} turn {i} {turn}: native={observed!r}, Lean={expected!r}")
        observed = {
            **pair.checkpoint(machine),
            "result": machine.result if isinstance(machine, Returned) else None,
            "status": machine.local.status if isinstance(machine, Returned) else None,
        }
        for key, expected in case["expected"].items():
            if observed[key] != expected:
                raise ValueError(f"{case['name']} {key}: native={observed[key]!r}, Lean={expected!r}")
        print(json.dumps({"case": case["name"], "prefixes": len(case["turns"]), **observed,
                          "calls": pair.calls}, separators=(",", ":")))


if __name__ == "__main__":
    with open(sys.argv[1]) as file:
        for case in json.load(file)["cases"]:
            run(case)
