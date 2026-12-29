# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Include the checked record declarations a worker depends on in package review."""
from collections import defaultdict
from hashlib import sha256

from .images import bounded_worker, selected_workers
from .manifest import encode


def _references(row):
    """Read Core.Ty nodes, including nested applications, never source spellings."""
    if isinstance(row, dict):
        match row:
            case {"named": {"name": name, "args": args}}:
                yield name
                row = args
            case ({"host": {"kind": {"record": {"name": name}}}} |
                  {"host": {"kind": {"slice": {"element": {"record": {"name": name}}}}}}):
                yield name
                return
            case _:
                row = row.values()
    for child in row:
        if isinstance(child, (dict, list)):
            yield from _references(child)


class WorkerLayouts:
    def __init__(self, project, nodes):
        self.records = {r["name"]: r for pkg in project.packages for r in project.images.header(pkg)["records"]}
        self.digests = {}
        # Follow fields, anchors and vtable slots by linked name, even across packages.
        self.edges = {name: set(_references(r)) for name, r in self.records.items()}
        self.extra = defaultdict(set)
        if not self.records:
            return
        for pkg in project.packages:
            header = project.images.header(pkg)
            for group in header["slices"]:
                name = bounded_worker(group)
                if name in nodes:
                    self.extra[name].update(_references(group["source"]))
            for name, bindings in header["methods"]:
                if name in nodes:
                    self.extra[name].update(_references(bindings))
                    # Family receivers, unlike exact selectors, are bare record keys.
                    self.extra[name].update(key for key, _ in bindings["families"])

    def needs_body(self, encoded):
        """Skip decoding bodies without either nominal tag in the canonical image."""
        return bool(self.records) and ('"named":' in encoded or '"host":' in encoded)

    def update(self, digest, member, checked):
        if not self.records:
            return
        roots = set(_references(member))
        roots.update(self.extra.get(member["signature"]["name"], ()))
        roots.update(name for name, _ in member["storage"])
        if checked is not None:
            # A layout query can lower to a literal with no nominal slot. Its
            # resolvedCall retains the operand until specialization.
            roots.update(_references(checked))
        if not roots:
            return
        for name in sorted(selected_workers(self.edges, roots) & self.records.keys()):
            if name not in self.digests:
                record = self.records[name]
                # Match Core's InputKey.record: field locations are diagnostic only.
                fields = [dict(f, location=None) for f in record["fields"]]
                self.digests[name] = sha256(encode(dict(record, fields=fields)).encode()).digest()
            digest.update(self.digests[name])
