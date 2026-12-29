"""Read a checked package and retain evidence that its inputs are current."""
from collections import defaultdict
from contextlib import closing, contextmanager
from itertools import chain
import time

from .admission import sources_current
from .build import Session
from .cache import Store, file_stamps, files_current, stamp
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
