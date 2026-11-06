"""Query published headers independently of optional procedure bodies."""
from pathlib import Path
import json
from threading import Lock

from manifest import encode


class Images:
    def __init__(self, store, work):
        self.store = store
        self.work = work
        self.units = {}
        self.paths = {}
        self.sequence = 0
        self.lock = Lock()

    def put(self, pkg, image):
        members = []
        for m in image["members"]:
            head = dict(m)
            body = head.pop("body")
            head["hasBody"] = body is not None
            if body is not None:
                self.store.save("body", encode([pkg.key, m["signature"]["name"]]), encode(body))
            members.append(head)
        header = dict(image, members=members)
        self.store.save("header", pkg.key, encode(header))
        with self.lock:
            self.units[pkg.key] = header
            self.paths.pop((pkg.key,True), None)
            self.paths.pop((pkg.key,False), None)

    def header(self, pkg):
        if pkg.key not in self.units:
            self.units[pkg.key] = self.store.json("header", pkg.key)
        return self.units[pkg.key]

    def unit(self, pkg, names=None, admission=False):
        header = self.header(pkg)
        members = []
        for m in header["members"]:
            d = m["signature"]
            if names is not None and d["name"] not in names:
                continue
            item = {k: v for k, v in m.items() if k != "hasBody"}
            required = d["params"] or d["isMethod"] or d.get("nativeLeaf") or d.get("tabulate") or d.get("byteMap") or header["methods"]
            keep = m["hasBody"] and (not admission or required)
            item["body"] = self.store.json("body", encode([pkg.key, d["name"]])) if keep else None
            members.append(item)
        return dict(header, members=members)

    def admission_path(self, pkg, full=False):
        key = (pkg.key, full)
        with self.lock:
            if key not in self.paths:
                path = self.work / f"dependency-{self.sequence}.json"
                self.sequence += 1
                path.write_text(encode(self.unit(pkg, admission=not full)))
                self.paths[key] = str(path)
            return self.paths[key]

    def link_inputs(self, packages, roots):
        calls, methods = {}, {}
        for p in packages:
            header = self.header(p)
            for m in header["members"]:
                calls[m["signature"]["name"]] = m["calls"]
            for n, row in header["methods"]:
                methods.setdefault(n, []).extend(target for _, target in row["targets"])
            for n, edit in header["residents"]:
                calls[n] = [*calls.get(n, []), edit["target"]]
        pending = list(roots)
        needed = set()
        while pending:
            name = pending.pop()
            if name in needed:
                continue
            needed.add(name)
            pending.extend(calls.get(name, []))
            pending.extend(methods.get(name, []))
        paths = []
        for i, pkg in enumerate(packages):
            path = self.work / f"link-{i}.json"
            path.write_text(encode(self.unit(pkg, names=needed)))
            paths.append(str(path))
        return paths
