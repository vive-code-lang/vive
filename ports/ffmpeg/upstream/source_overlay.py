"""Compose FFmpeg provider changes against the release source they were written for."""
from pathlib import Path
import subprocess
import tempfile


def source_paths(patches, directory, env):
    if not patches:
        return set()
    result = subprocess.run(["git", "apply", "--numstat", "-z", "--exclude=configure", *patches],
                            cwd=directory, env=env, check=True, capture_output=True, text=True)
    return {item.split("\t", 2)[2] for item in result.stdout.split("\0") if item}


def old_contexts(patch):
    """The complete before-image of each hunk, including its unchanged context."""
    name = None
    before = None
    for line in patch.read_bytes().splitlines():
        if line.startswith((b"--- a/", b"--- /dev/null")):
            if before is not None:
                yield name, before
            name = line[4:].split(b"\t", 1)[0].removeprefix(b"a/").decode()
            before = None
        elif line.startswith(b"@@ "):
            if before is not None:
                yield name, before
            before = []
        elif before is not None and line[:1] in (b" ", b"-"):
            before.append(line[1:])
    if before is not None:
        yield name, before


def unique_contexts(patch, overlap, base, current):
    checked = set()
    for name, lines in old_contexts(patch):
        if name not in overlap:
            continue
        checked.add(name)
        if not lines:
            return False
        needle = b"\n" + b"\n".join(lines) + b"\n"
        for files, required in ((base, False), (current, True)):
            data = b"\n" + (files[name] or b"").removesuffix(b"\n") + b"\n"
            pos = data.find(needle)
            if (pos < 0 and required) or (pos >= 0 and data.find(needle, pos + 1) >= 0):
                return False
    return checked == overlap


def read(path):
    return path.read_bytes() if path.is_file() else None


def replace(path, data):
    if data is None:
        path.unlink(missing_ok=True)
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


def apply_source_patch(stock, tree, patch, env, prerequisites=()):
    if prerequisites:
        names = source_paths([patch], tree, env)
        includes = [f"--include={name}" for name in names]
        with tempfile.TemporaryDirectory(dir=tree.parent) as tmp:
            ancestor = Path(tmp)
            for name in names:
                replace(ancestor / name, read(stock / name))
            for prerequisite in prerequisites:
                result = subprocess.run(["git", "apply", *includes, prerequisite], cwd=ancestor,
                                        env=env, capture_output=True)
                if result.returncode:
                    raise ValueError(f"{patch}: cannot construct the declared base {prerequisite}: {result.stderr.decode()}")
            return apply_source_patch(ancestor, tree, patch, env)

    names = source_paths([patch], tree, env)
    if not names:
        return
    cmd = ["git", "apply", "--exclude=configure", patch]
    base = {name: read(stock / name) for name in names}
    current = {name: read(tree / name) for name in names}
    overlap = {name for name in names if current[name] != base[name]}
    if not overlap:
        result = subprocess.run(cmd, cwd=tree, env=env, capture_output=True)
        if result.returncode:
            raise ValueError(f"{patch}: {result.stderr.decode()}")
        return

    # Applying directly to a modified file can silently move a short, repeated
    # hunk into a different function. Integrate changes at their original site.
    with tempfile.TemporaryDirectory(dir=tree.parent) as tmp:
        variant = Path(tmp)
        for name, data in base.items():
            replace(variant / name, data)
        applied = subprocess.run(cmd, cwd=variant, env=env, capture_output=True)
        changes = {}
        conflicts = []
        if applied.returncode == 0:
            for name in names:
                incoming = read(variant / name)
                if incoming == base[name] or incoming == current[name]:
                    continue
                if name not in overlap:
                    changes[name] = incoming
                elif None in (base[name], current[name], incoming):
                    conflicts.append(name)
                else:
                    merge = subprocess.run(["git", "merge-file", "-p", tree / name, stock / name,
                                            variant / name], capture_output=True)
                    if merge.returncode:
                        conflicts.append(name)
                    else:
                        changes[name] = merge.stdout
            if not conflicts:
                for name, data in changes.items():
                    replace(tree / name, data)
                return
        # Some providers intentionally extend a prerequisite. Allow direct
        # application only where its original hunk identifies one site.
        if unique_contexts(patch, overlap, base, current):
            direct = subprocess.run(cmd, cwd=tree, env=env, capture_output=True)
            if direct.returncode == 0:
                return
            detail = direct.stderr.decode().strip()
        else:
            detail = "ambiguous or replaced hunk context"
        raise ValueError(f"{patch}: {detail} in {', '.join(sorted(conflicts or overlap))}")
