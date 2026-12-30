"""Read a checked package and retain evidence that its inputs are current."""
from collections import defaultdict
from contextlib import closing, contextmanager
from itertools import chain
import time

from .admission import sources_current
from .build import Session
from .cache import Store, file_stamps, files_current, stamp
from .contracts import issuing_file, public_workers, receiver_name
from .images import bounded_worker
from .manifest import resolve


@contextmanager
def checked_package(root, features, binary, compiler, work):
    started = time.time_ns()
    packages = resolve(root, features)
    inputs = file_stamps(path for pkg in packages for path in pkg.manifest_inputs)
    for pkg in packages:
        if pkg.contract:
            inputs.update(file_stamps([pkg.path.parent / pkg.contract]))
    # Do not mix a manifest read before a replacement with its new stamp.
    if any(info[-1] > started for info in inputs.values()):
        raise ValueError(f"stale package selection: {root}")
    with closing(Store(work, packages[-1].path, binary)) as store:
        session = Session(store, work, compiler, [str(binary), stamp(binary)], None, defaultdict(list))
        project = session.admit(packages, located=False)
        receipts = [(packages[i], row) for i, row in project.receipts]
        yield session, project, inputs, receipts


def verify(package, inputs, receipts):
    if not files_current(inputs) or any(not sources_current(pkg, row) for pkg, row in receipts):
        raise ValueError(f"stale package inputs: {package}; rerun the review")


def review_roots(project):
    """Collect local workers, registered operations and the root's public reexports."""
    root = project.packages[-1]
    own = project.images.header(root)
    modules = [m for m in own.get("logical", {}).values() if m["package"] == root.identity]
    roots = public_workers(project, modules)
    # A packed unit contains the entire supplier graph. Embedding a
    # dependency neither exports its other entries nor makes them callers.
    prefix = root.identity + "/"
    roots.update(sig["name"] for m in own["members"]
                 if issuing_file(sig := m["signature"]).startswith(prefix))
    # Core.Methods.registrar: local operations are already roots. A
    # local nominal can register an imported method using an imported
    # implementation, even if no local body calls either worker.
    if root.binary and own["methods"]:
        records = {r["name"] for r in own["records"] if r["origin"].startswith(prefix)}
        roots.update(name for name, bindings in own["methods"]
                     if any(receiver_name(key) in records for kind in ("targets", "receivers", "families")
                            for key, _ in bindings[kind]))
    else:
        roots.update(name for name, _ in own["methods"])

    # A slice's published symbol names the source, not the checked worker.
    principals = {s["source"]["name"]: bounded_worker(s)
                  for pkg in project.packages for s in project.images.header(pkg)["slices"]
                  if s["source"]["name"] in roots}
    roots.update(principals.values())
    return roots, principals


def direct_calls(body):
    """Yield the checked operation with its physical argument positions and exits."""
    for pc, instruction in enumerate(body["code"]):
        if isinstance(instruction, dict) and (step := instruction.get("step")):
            op = step["op"]
            if isinstance(op, dict) and "call" in op:
                yield pc, step, op["call"]


def checked_steps(body):
    """Keep physical slot order and executable operations, not source locations."""
    decl = body["decl"]
    fields = ("name", "ty", "live", "binding", "loanFrom", "otherOrigins", "secondView", "placeHome")
    slots = [{key: arg[key] for key in fields if key in arg} for arg in chain(decl["args"], decl["locals"])]
    return dict(slots=slots, inputs=len(decl["args"]), success=decl["yes"], refusal=decl["no"],
                code=body["code"], unwind=body["unwind"], forgets=body["forgets"], occupied=body["occupied"])
