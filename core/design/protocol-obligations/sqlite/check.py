"""Exercise a parent and its statements against the host's real SQLite library."""
import argparse
import os
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent


def reconcile(log):
    cases = log.split("\ncase ")[1:]
    for case in cases:
        name, *events = case.strip().splitlines()
        connections, statements = set(), {}
        prepared, finalized = [], []
        for event in events:
            action, db, stmt, code = event.split()
            rc = int(code)
            if action == "open":
                assert rc == 0 and db not in connections
                connections.add(db)
                continue
            assert db in connections, event
            if action == "prepare" and rc == 0:
                assert stmt != "0" and stmt not in statements
                statements[stmt] = db
                prepared.append((db, stmt))
            if action == "step" or action == "finalize":
                assert statements[stmt] == db, event
            if action == "finalize":
                del statements[stmt]
                finalized.append((stmt, rc))
            if action == "close":
                if rc == 5:
                    assert name == "native-busy" and db in statements.values()
                else:
                    assert rc == 0 and db not in statements.values(), event
                    connections.remove(db)
            assert action != "defer", event
        assert not connections and not statements, name
        if name.startswith("pair"):
            mode = int(name.split()[-1])
            assert prepared[0][0] != prepared[1][0]
            if mode != 2:
                assert prepared[2][0] == prepared[0][0]
                first = prepared[0 if mode == 3 else 2][1]
                assert finalized[0] == (first, int(mode == 1))
        elif name.startswith("recover") and name.endswith(" 1"):
            assert finalized[0][1] == 1 and prepared[-1][0] == prepared[0][0]
        elif name == "deeper":
            assert len(prepared) == 3 and len({db for db, _ in prepared}) == 1
            assert finalized == [(prepared[i][1], 0) for i in (1, 2, 0)]
    assert len(cases) == 14


def run(vive, native, runtime, out):
    def cmd(args, **kw):
        return subprocess.run(args, text=True, capture_output=True, check=True, cwd=out, **kw)

    out.mkdir(parents=True, exist_ok=True)
    module, client = HERE / "database.vive", HERE / "client.vive"
    cmd([vive, "check", client])
    for name in ("pair", "recover", "deeper"):
        (out / f"{name}.c").write_text(cmd([native, "export", client, name, f"vive_{name}",
                                             "--trust-foreign-module", module]).stdout)

    # Clients cannot close through the statement, discard it, or extract the pointer.
    (out / "database.vive").write_bytes(module.read_bytes())
    live_query = "in q:Queries<Statement> ok - err q"
    for name, signature, body, diagnostic in (
        ("early", live_query, "  call db_close q ?\n  return ok", "expected Database, found Queries"),
        ("reuse", "in db:Database mode:word q?:Queries<Statement> ok mode q err db mode",
         "  call query_first db mode q ?\n  call db_close db ?\n  return ok", "'db' is not definitely live"),
        ("abandon", live_query, "  return ok", "must be vacant"),
        ("extract", live_query, "  locals db:Database s:Statement\n  unpack q db s\n  return ok", "private"),
    ):
        path = out / f"{name}.vive"
        path.write_text(f"import database.vive\nproc {name} {signature}\n{body}\nend\n")
        result = subprocess.run([vive, "check", path], text=True, capture_output=True)
        (out / f"{name}.stderr").write_text(result.stderr)
        assert result.returncode == 1 and diagnostic in result.stderr, (name, result.stderr)

    for name, flags in (("gcc", ["gcc-13", "-O3"]), ("clang", ["clang-18", "-O3"]),
                        ("san", ["gcc-13", "-O1", "-g", "-fsanitize=address,undefined",
                                 "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"])):
        cmd([*flags, "-std=c11", f"-I{runtime}", "pair.c", "recover.c", "deeper.c", HERE / "sqlite.c", HERE / "observe.c",
             "-lsqlite3", "-o", name])
        result = cmd([out / name], env={**os.environ, "ASAN_OPTIONS": "detect_leaks=1:abort_on_error=1",
                                        "UBSAN_OPTIONS": "halt_on_error=1"})
        (out / f"{name}.log").write_text(result.stdout)
        reconcile(result.stdout)
        wrong = f"{name}-wrong-parent"
        cmd([*flags, "-std=c11", f"-I{runtime}", "pair.c", HERE / "sqlite.c", HERE / "wrong_parent.c",
             "-Wl,--wrap=vsql_open,--wrap=vsql_parent,--wrap=vsql_prepare", "-lsqlite3", "-o", wrong])
        for site in ("lookup", "prepare"):
            alternate = cmd([out / wrong, site])
            (out / f"{wrong}-{site}.log").write_text(alternate.stdout)
            assert alternate.stdout.splitlines().count("close 0") == 2
        print(f"{name}: {result.stdout.splitlines()[0]}, 13 checked calls, strict close and both provider controls")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--vive", type=Path, required=True)
    p.add_argument("--native", type=Path, required=True)
    p.add_argument("--runtime", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    run(*(getattr(args, key).resolve() for key in ("vive", "native", "runtime", "out")))
