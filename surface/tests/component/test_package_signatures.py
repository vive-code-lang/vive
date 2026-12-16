"""Check callable names, declarations and promises through source and archived imports."""
import ctypes
import json
import shutil
import subprocess
import unittest

if __name__ == "__main__":
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))

from surface.tests.fixtures.packages import ROOT, PackageCase, workspace

EXAMPLES = ROOT / "surface/tests/queries/package-signatures"


def package(root, name, source, extra=""):
    folder = root / name
    folder.mkdir()
    (folder / "unit.vive").write_text(source)
    (folder / "vive.toml").write_text(f'[package]\nname="{name}"\nversion="1"\nlanguage="1"\n'
                                     'sources=["unit.vive"]\n' + extra)
    return folder


def hints(row):
    return {call["form"]: call["text"] for call in row["calls"]}


class PackageSignatures(PackageCase):
    def test_local_call_forms_select_the_inspected_workers(self):
        header = """variant Pick = Value n:word derive copy forget
type Flag = Pick
fn Value(amount:word) -> item:Flag => Pick.Value(amount +% 1)
fn clz(amount:word) -> count:word => amount +% 2
fn sizeof<T:integer>() -> width:word => 29
pub fn step(amount:word):word
"""
        with workspace() as root:
            app = package(root, "pick", header + "  return amount\n")
            path = app / "unit.vive"
            rows = json.loads(subprocess.check_output([ROOT / "vive", "signature", path]))["signatures"]
            calls = {row["name"]: hints(row) for row in rows}
            local, = self.invoke(root, "signature", app, "--entry", "unit.vive#Value")["signatures"]
            self.assertEqual(hints(local)["assignment"], calls["Value"]["assignment"])
            body = ["let item:Flag", calls["Value"]["assignment"], calls["clz"]["binding"],
                    calls["sizeof"]["binding"].replace("<T>", "<u16>"), "match item",
                    "  Value(x) => return x +% width +% count"]
            path.write_text(header + "".join("  " + line + "\n" for line in body))
            self.assertEqual(self.invoke(root, "run", app, "--entry", "step", "--inputs", "17")["result"], 66)

    def test_quoted_signature_examples_execute_in_an_importing_package(self):
        with workspace() as root:
            provider = package(root, "names", "pub fn `foo-id`(base:word=7, `my-id`:word) -> `true`:word => `my-id` + base\n")
            row, = self.invoke(root, "signature", provider, "--entry", "foo-id")["signatures"]
            self.assertEqual(row["parameters"][1]["name"], "my-id")
            self.assertEqual(row["success"][0]["name"], "true")
            calls = hints(row)
            client = package(root, "client", "", '[dependencies]\nnames="../names"\n')
            for form in ("binding", "assignment", "explicit"):
                with self.subTest(form=form):
                    body = [calls["import"], "pub fn run(`my-id`:word):word"]
                    if form != "binding":
                        body.append("  let `true`:word")
                    if form == "explicit":
                        body.append("  base := 7")
                    body.extend(["  " + calls[form], "  return `true`"])
                    if form == "explicit":
                        body.extend(["  refused:", "  fail"])
                    (client / "unit.vive").write_text("\n".join(body) + "\n")
                    result = self.invoke(root, "run", client, "--entry", "run", "--inputs", "8")
                    self.assertEqual(result["result"], 15)

    def test_entry_can_reexport_a_sibling_listed_in_the_same_unit(self):
        with workspace() as root:
            demo = root / "combined"
            demo.mkdir()
            (demo / "vive.toml").write_text('[package]\nname="combined"\nversion="1"\nlanguage="1"\n'
                                            'sources=["client.vive", "api.vive"]\n')
            (demo / "api.vive").write_text("pub fn twice(x:word):word => x * 2\n")
            (demo / "client.vive").write_text('pub import "api.vive" (twice)\n'
                                              'pub fn main():word => twice(37)?\n')
            self.assertEqual(self.invoke(root, "run", demo, "--entry", "main")["result"], 74)

    def test_body_defined_public_helper_can_consume_one_owner_at_a_time(self):
        with workspace() as root:
            demo = package(root, "cells", """pub resource Cell raw:word
pub fn detach(take cell:Cell) -> raw:word
  unpack cell raw
pub fn total(take left right:Cell):word
  return detach(move left)? +% detach(move right)?
pub fn main():word => total(Cell(19), Cell(23))?
""")
            self.assertEqual(self.invoke(root, "run", demo, "--entry", "main")["result"], 42)

    def test_physical_and_logical_entries_survive_without_bodies(self):
        with workspace() as root:
            source = shutil.copytree(ROOT / "core/tests/integration/packages/mixed", root / "packet")
            physical, logical = self.invoke(root, "signature", source)["signatures"]
            self.assertEqual([physical["name"], logical["name"]], ["packet.accept", "packet.valid"])
            self.assertEqual(physical["declaration"]["file"], "packets@1/client.vive")
            self.assertEqual(physical["frame"]["err"], ["input:bytes", "index:word"])
            self.assertEqual(logical["declaration"]["file"], "packets@1/policy.vive")
            self.assertEqual([p["name"] for p in logical["parameters"]], ["input", "index"])
            private, = self.invoke(root, "signature", source, "--entry", "reader.vive#read")["signatures"]
            self.assertFalse(private["public"])
            self.assertEqual(private["scope"], "local")
            promise = self.invoke(root, "contract", source, "--entry", "packet.valid")
            archive = root / "packet.vpkg"
            self.invoke(root, "pack", source, "-o", archive)
            shutil.rmtree(source)
            for row in (physical, logical, private):
                self.assertEqual(self.invoke(root, "signature", archive, "--entry", row["name"])["signatures"], [row])
            self.assertEqual(self.invoke(root, "contract", archive, "--entry", "packet.valid"), promise)
            self.assertIn("S_SIGNATURE", self.invoke(root, "signature", archive, "--entry", "packet.read", expected=1))
            missing = self.invoke(root, "run", archive, "--entry", "packet.valid", "--inputs", "hex:01", "0", expected=1)
            self.assertIn("--body 'packet.valid'", missing)

    def test_aliases_share_a_definition_and_both_namesakes(self):
        with workspace() as root:
            leaf = package(root, "provider", """pub fragment step(place n)
  n +%= 2
pub fn step(x:word) -> y:word
  return x + 1
pub signature Params(x:word)
""")
            app = package(root, "tools", "pub import provider (step as next)\n",
                          '[[module]]\nname="bits.lanes"\nsources=["export.vive"]\n'
                          '[dependencies]\nprovider={path="../provider"}\n')
            (app / "export.vive").write_text("pub import provider (step as next, Params as Arguments)\n")
            report = self.invoke(root, "signature", app)
            self.assertEqual([r["name"] for r in report["signatures"]], ["bits.lanes.next", "next"])
            self.assertEqual([r["name"] for r in report["templates"]], ["bits.lanes.Arguments", "bits.lanes.next", "next"])
            proc, fragment = report["signatures"][0], report["templates"][1]
            self.assertEqual(proc["declaration"]["file"], "provider@1/unit.vive")
            self.assertEqual(fragment["declaration"]["line"], 1)
            promise = self.invoke(root, "contract", app)
            self.assertEqual(promise["bits.lanes.next"], promise["next"])
            archive = root / "tools.vpkg"
            self.invoke(root, "pack", app, "--body", "*", "-o", archive)
            shutil.rmtree(app)
            shutil.rmtree(leaf)
            self.assertEqual(self.invoke(root, "signature", archive), report)
            self.assertEqual(self.invoke(root, "contract", archive), promise)
            selected = self.invoke(root, "signature", archive, "--entry", "bits.lanes.next")
            self.assertEqual(selected, {"signatures": [proc], "templates": [fragment]})
            call = hints(proc)
            client = package(root, "caller", f"""{call['import']}
pub fn one({hints(report['templates'][0])['splice']}):word
  {call['binding']}
  n := y
  {hints(fragment)['expand']}
  return n
""", '[dependencies]\ntools={artifact="../tools.vpkg"}\n')
            self.assertEqual(self.invoke(root, "run", client, "--entry", "one", "--inputs", "40")["result"], 43)

    def test_catalog_selects_the_named_public_module(self):
        with workspace() as root:
            provider = package(root, "names", """pub codes Names = start stop
pub fn start_step():word
  return 7
""")
            client = package(root, "catalog", "pub fn stop_step():word\n  return 8\n",
                             '[[module]]\nname="net"\nsources=["net.vive"]\n'
                             '[[exports]]\nprefix="vive_net_"\nprocedures="net.Commands::*_step net.count"\n'
                             '[dependencies]\nnames={path="../names"}\n')
            (client / "net.vive").write_text("pub import names (Names as Commands, start_step)\n"
                                             "pub fn count():word\n  return Commands::*.len\n")
            manifest = client / "vive.toml"
            self.invoke(root, "pack", provider, "-o", root / "names.vpkg")
            for kind in ("source", "archive"):
                if kind == "archive":
                    manifest.write_text(manifest.read_text().replace('path="../names"', 'artifact="../names.vpkg"'))
                library = root / (kind + ".so")
                self.invoke(root, "build", client, "-o", library)
                lib = ctypes.CDLL(str(library))
                self.assertFalse(hasattr(lib, "vive_net_stop_step"))
                out = ctypes.c_uint64()
                self.assertTrue(lib.vive_net_start_step(ctypes.byref(out)))
                self.assertEqual(out.value, 7)
                self.assertTrue(lib.vive_net_count(ctypes.byref(out)))
                self.assertEqual(out.value, 2)

    def test_shared_formal_labels_control_named_forwarding_and_promises(self):
        with workspace() as root:
            provider = package(root, "slots", "", '[[module]]\nname="api"\ninterface="decl.vive"\nsources=["impl.vive"]\n')
            decl, body = provider / "decl.vive", provider / "impl.vive"
            decl.write_text("pub fn select(x:word, offset:word=1):word\n")
            body.write_text("implements select(here, count)\n  return here + count\n")
            client = package(root, "client", "import slots.api as m\npub fn run(x y:word):word\n  return m.select(..)?\n",
                             '[dependencies]\nslots={path="../slots"}\n')
            args = ("run", client, "--entry", "run", "--inputs", "3", "7")
            self.assertEqual(self.invoke(root, *args)["result"], 4)
            promised = self.invoke(root, "contract", provider)
            (provider / "api.json").write_text(json.dumps(promised))
            path = provider / "vive.toml"
            manifest = path.read_text()
            path.write_text(manifest.replace("[package]", '[package]\ncontract="api.json"'))
            body.write_text(body.read_text().replace("here", "other"))
            self.assertEqual(self.invoke(root, *args)["result"], 4)
            decl.write_text(decl.read_text().replace("x:word", "y:word"))
            self.assertIn("api.select.frame changed", self.invoke(root, "check", client, expected=1))
            path.write_text(manifest)
            self.assertEqual(self.invoke(root, *args)["result"], 8)

    def test_aliased_loan_keeps_its_declared_input_path(self):
        with workspace() as root:
            leaf = package(root, "leaf", "", '[[module]]\nname="api"\ninterface="decl.vive"\nsources=["impl.vive"]\n')
            (leaf / "decl.vive").write_text("pub type Window = bytes\npub signature In(src:Window)\n"
                                            "pub fn borrow(..left:In) -> result:Window\n")
            (leaf / "impl.vive").write_text("implements borrow(here)\n  return here\n")
            local, = self.invoke(root, "signature", leaf, "--entry", "impl.vive#borrow")["signatures"]
            self.assertEqual(local["success"][0]["type"], "leaf.api.Window@left.src")
            self.invoke(root, "pack", leaf, "-o", root / "leaf.vpkg")
            app = package(root, "app", "pub import leaf.api (Window as Span, borrow as view)\n",
                          '[dependencies]\nleaf={artifact="../leaf.vpkg"}\n')
            row, = self.invoke(root, "signature", app, "--entry", "view")["signatures"]
            self.assertEqual(row["success"][0]["type"], "Span@left.src")

    def test_nominal_alias_and_local_namesake_remain_distinct(self):
        with workspace() as root:
            package(root, "leaf", """pub record Cell value:word derive copy forget
pub fn read(cell:Cell):word
  return cell.value
pub fn head(src:bytes) -> first:bytes@src
  return src
""")
            app = package(root, "application", """pub import leaf (Cell as Item, read as get, head as view)
pub record Cell other:word derive copy forget
fn read(cell:Cell):word
  return cell.other
pub fn run():word
  own := read(Cell(2))?
  value := get(Item(3))?
  return own + value
""", '[dependencies]\nleaf={path="../leaf"}\n')
            rows = {r["name"]: r for r in self.invoke(root, "signature", app)["signatures"]}
            self.assertEqual(rows["get"]["parameters"][0]["type"], "Item")
            self.assertEqual(rows["view"]["success"][0]["type"], "bytes@src")
            self.assertNotIn("read", rows)
            self.assertEqual(self.invoke(root, "run", app, "--entry", "run")["result"], 5)
            body = app / "unit.vive"
            body.write_text(body.read_text().replace("get(Item(3))", "get(Cell(3))"))
            self.invoke(root, "check", app, expected=1)

    def test_imported_family_issues_a_private_worker_in_the_caller(self):
        with workspace() as root:
            package(root, "factory", "pub family Make name\n  fn name<T:key>(x:T):T => x\n")
            app = package(root, "app", "import factory (Make)\ninstantiate Make echo\n",
                          '[dependencies]\nfactory="../factory"\n')
            row, = self.invoke(root, "signature", app, "--entry", "unit.vive#echo")["signatures"]
            self.assertFalse(row["public"])
            self.assertEqual(row["declaration"]["file"], "factory@1/unit.vive")

    def test_fixed_and_generic_types_have_distinct_names(self):
        with workspace() as root:
            source = """type T = u16
signature Echo(data:T):T
fn echo<T:key>:Echo => data
signature Row(xs:T[])
pub fn same(..first:Row) -> kept:T[]@first.xs
  return first.xs
signature Read(data:T)
pub signature Both<T:integer>(..Read, extra:T):word
pub fn score:Both => word(echo<word>(data)? +% 1) + word(extra)
"""
            firm = package(root, "firm", source)
            app = package(root, "buyer", "pub import firm (score)\npub fn run():word => score<word>(65535,3)?\n",
                          '[dependencies]\nfirm="../firm"\n')

            def types(pkg, name):
                row, = self.invoke(root, "signature", pkg, "--entry", name)["signatures"]
                return [p["type"] for p in row["parameters"]]

            same, = self.invoke(root, "signature", firm, "--entry", "same")["signatures"]
            self.assertEqual(same["success"][0]["type"], "firm@1/unit.vive::T[]@first.xs")
            self.assertEqual(same["frame"]["ok"][0], "first.xs:slice<firm@1/unit.vive::T>")
            self.assertEqual(types(app, "score"), ["firm@1/unit.vive::T", "T"])
            self.assertEqual(self.invoke(root, "run", app, "--entry", "run")["result"], 3)
            (firm / "unit.vive").write_text("pub " + source)
            both, = self.invoke(root, "signature", firm, "--entry", "Both")["templates"]
            self.assertEqual([p["type"] for p in both["parameters"]], ["firm.T", "T"])
            self.assertEqual(types(firm, "score"), ["firm.T", "T"])
            self.assertEqual(types(firm, "unit.vive#echo"), ["firm.T"])
            self.assertIn("S_SIGNATURE", self.invoke(root, "signature", app, "--entry", "unit.vive#echo", expected=1))

    def test_declared_worker_authority_survives_pack_and_reexport(self):
        with workspace() as root:
            lib = package(root, "effects", (EXAMPLES / "effects-source.vive").read_text())
            archive = root / "effects.vpkg"
            self.invoke(root, "pack", lib, "-o", archive)
            app = package(root, "forward", "pub import effects (run as act, pure)\n",
                          '[dependencies]\neffects={artifact="../effects.vpkg"}\n')
            act, pure = self.invoke(root, "signature", app)["signatures"]
            self.assertEqual(act["effects"], ["spawn"])
            self.assertNotIn("effects", pure)
            body = lib / "unit.vive"
            body.write_text(body.read_text().replace("run(x:N):N !{spawn}", "run(x:N):N"))
            self.assertIn("spawn", self.invoke(root, "check", lib, expected=1))

    def test_generic_query_requires_consistent_module_origins(self):
        with workspace() as root:
            pkg = package(root, "extrema", (EXAMPLES / "source.vive").read_text())
            choose, maximum = self.invoke(root, "signature", pkg)["signatures"]
            self.assertEqual(maximum["type_params"], ["T"])
            self.assertEqual(choose["success"][0]["type"], "Count")
            modules = self.invoke(root, "interface", pkg)["modules"]
            modules["other@1/"] = modules["extrema@1/"]
            request = root / "request.json"
            request.write_text(json.dumps(dict(identity="extrema@1", logical=modules, headers=[],
                                               templates=[], templateBindings=[], entry="choose")))
            run = subprocess.run([ROOT / "core/.lake/build/bin/packageCore", "signature", request, root / "reply.json"],
                                 capture_output=True, text=True)
            self.assertEqual(run.returncode, 1)
            self.assertIn("canonical module origin", run.stderr)


if __name__ == "__main__":
    unittest.main()
