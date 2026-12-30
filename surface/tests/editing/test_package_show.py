"""Inspect admitted bindings, including changes invisible in a caller's signature."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from core.tools.packages.show import main


class PackageShow(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        (self.root / "vive.toml").write_text('[package]\nlanguage="1"\nname="prices"\nversion="1"\n')
        self.source = self.root / "lib.vive"

    def show(self, entry, *flags, status=0, project=None):
        out, err = StringIO(), StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            code = main([entry, "--project", str(project or self.root), *flags])
        self.assertEqual(code, status, err.getvalue())
        if status:
            self.assertEqual(out.getvalue(), "")
            return err.getvalue()
        return json.loads(out.getvalue()) if "--json" in flags else out.getvalue()

    def test_trailing_operand_moves_but_named_override_keeps_its_role(self):
        def bindings(extra):
            self.source.write_text(f"""fn total(base:word, units:word=2{extra}):word => base * units
pub fn positional(base:word):word => total(.., 5)
pub fn named(base:word):word => total(.., units: 5)
""")
            report = self.show("total", "--callers", "--json")
            result = {}
            for row in report["callers"]:
                site, = row["calls"]
                self.assertEqual(site["callee"], "prices@1/lib.vive::total")
                inputs = [arg for arg in site["arguments"] if arg["mode"] != "output"]
                self.assertEqual((inputs[0]["formal"], inputs[0]["place"], inputs[0]["mode"]),
                                 ("base", "base", "read"))
                result[row["procedure"].split("::")[1]] = {
                    a["formal"]: (a["literal"], a["default"]) for a in inputs[1:]}
            return result

        old = {"units": ("5", "2")}
        self.assertEqual(bindings(""), {"positional": old, "named": old})
        self.assertEqual(bindings(", fee:word=7"), {
            "positional": {"units": ("2", "2"), "fee": ("5", "7")},
            "named": {"units": ("5", "2"), "fee": ("7", "7")}})

    def test_override_and_explicit_default_value(self):
        self.source.write_text("""fn charge(base fee:word, scale:word=3):word => (base + fee) * scale
pub fn price(base fee:word):word => charge(.., fee: base, scale: 3)
""")
        report = self.show("price", "--examples", "--json")
        call, = report["calls"]
        self.assertEqual([a["place"] for a in call["arguments"][:2]], ["base", "base"])
        self.assertNotEqual(call["success"], call["refusal"])
        self.assertEqual(call["arguments"][2]["default_used"], "unknown")
        self.assertTrue(any("price(base, fee)" in e["text"] for e in report["examples"]))
        self.assertNotIn("steps", report)
        self.assertIn("fee=base", self.show("price"))

    def test_file_and_export_select_the_same_slice_worker(self):
        self.source.write_text("""pub fn quantity(edit child:mutslice<word>, n:word=7):word
  return n
""")
        public = self.show("quantity", "--effects", "--json")
        local = self.show("lib.vive#quantity", "--effects", "--json")
        signature = public["signature"]
        self.assertEqual((signature["name"], signature["scope"], signature["public"]), ("quantity", "package", True))
        self.assertEqual(signature["parameters"], [
            dict(name="child", mode="edit", type="mutslice<word>"),
            dict(name="n", mode="read", type="word", default="7")])
        self.assertEqual(signature["success"], [dict(name="", type="word")])
        self.assertEqual(signature["failure"], [])
        self.assertEqual(public["procedure"], "prices@1/lib.vive::quantity")
        self.assertEqual(public["calls"], [])
        self.assertEqual(public["effects"]["effective"], [])
        self.assertEqual(local, dict(public, entry="lib.vive#quantity",
                                     signature=dict(signature, name="lib.vive#quantity", scope="local")))

    def test_ambient_leaf_is_local_even_without_a_procedure_header(self):
        self.source.write_text("""ambient fn convert_unsigned = f32.from_u32
pub fn unsigned_sample(raw:word) -> result:f32
  invoke convert_unsigned raw result ?
""")
        local = self.show("lib.vive#convert_unsigned", "--callers", "--json")
        caller, = local["callers"]
        self.assertEqual(caller["procedure"], "prices@1/lib.vive::unsigned_sample")
        self.assertEqual(local["procedure"], "prices@1/lib.vive::convert_unsigned")
        self.assertIsNone(local["signature"])
        with (self.root / "vive.toml").open("a") as manifest:
            manifest.write('sources=["lib.vive", "other.vive"]\n')
        (self.root / "other.vive").write_text("fn convert_unsigned(n:word):word => n\n")
        error = json.loads(self.show("convert_unsigned", "--json", status=2))
        self.assertEqual(error["message"], "ambiguous procedure 'convert_unsigned': "
                         "lib.vive#convert_unsigned, other.vive#convert_unsigned")

    def test_local_edit_handler_never_selects_a_resident_adapter(self):
        for visibility in ("pub ", ""):
            self.source.write_text(f"""pub record Row repr C items:array<word,2> derive copy forget
{visibility}fn increment(edit x:word)
  x +%= 1
pub fn first(edit row:Row)
  edit.call increment row.items 0 ?
pub fn last(edit row:Row)
  edit.call increment row.items 1 ?
""")
            direct = self.show("increment", "--expanded", "--json")
            local = self.show("lib.vive#increment", "--expanded", "--json")
            self.assertEqual(local["worker"], direct["worker"])
            self.assertEqual(local["steps"], direct["steps"])
            self.assertEqual(local["steps"]["inputs"], 1)
            self.assertEqual(local["calls"], [])
            self.assertEqual(local["signature"]["parameters"], [dict(name="x", mode="edit", type="word")])
            self.assertEqual(local["signature"]["public"], bool(visibility))

    def test_private_slice_adapters_do_not_hide_distinct_declarations(self):
        with (self.root / "vive.toml").open("a") as manifest:
            manifest.write('sources=["lib.vive", "other.vive"]\n')
        self.source.write_text("""pub fn rate(n:word):word !{spawn} => n
fn quantity(edit child:mutslice<word>, n:word=7):word => rate(n)
pub fn sample():word !{spawn}
  using data:buffer<word> := ..0
  return quantity(edit data[..])
""")
        (self.root / "other.vive").write_text("fn quantity(edit child:mutslice<word>, n:word=9):word => n\n")
        error = json.loads(self.show("quantity", "--json", status=2))
        self.assertEqual(error["message"], "ambiguous procedure 'quantity': lib.vive#quantity, other.vive#quantity")
        first = self.show("lib.vive#quantity", "--effects", "--json")
        second = self.show("other.vive#quantity", "--effects", "--json")
        self.assertNotEqual(first["worker"], second["worker"])
        self.assertEqual([r["signature"]["parameters"][1]["default"] for r in (first, second)], ["7", "9"])
        call, = first["calls"]
        self.assertEqual(call["callee"], "prices@1/lib.vive::rate")
        self.assertEqual(first["effects"]["effective"], ["spawn"])
        self.assertEqual(second["calls"], [])
        self.assertEqual(second["effects"]["effective"], [])

    def test_private_transitive_effect_even_without_launch(self):
        self.source.write_text("""pub fn leaf(x:word):word !{spawn} => x
fn relay(x:word):word => leaf(x)
fn helper(x:word):word => relay(x)
pub fn run(x:word):word !{spawn} => helper(x)
""")
        report = self.show("lib.vive#helper", "--effects", "--json")
        effects = report["effects"]
        self.assertEqual((effects["declared"], effects["effective"]), ([], ["spawn"]))
        self.assertEqual([(r["procedure"], r["declared"], r["effective"]) for r in effects["dependencies"]], [
            ("prices@1/lib.vive::relay", [], ["spawn"]),
            ("prices@1/lib.vive::leaf", ["spawn"], ["spawn"])])

    def test_expanded_specialization_and_loan(self):
        self.source.write_text("""fn first<T>(x:T,y:T):T => x
pub fn pick(x y:word):word => first<word>(x, y)
pub record Row n:word
pub fn lend(left right:&Row) -> item:&word@right => &right.n
""")
        report = self.show("pick", "--expanded", "--json")
        call, = report["calls"]
        self.assertEqual(call["types"], ["word"])
        self.assertTrue(any("<word>" in label for label, _ in report["specializations"]["instances"]))
        steps = self.show("lend", "--expanded", "--json")["steps"]
        self.assertEqual(steps["slots"][2]["loanFrom"], "right")
        self.assertIn("item", steps["success"])
        self.assertNotIn("item", steps["refusal"])

    def test_expanded_fault_cleanup(self):
        self.source.write_text("""pub proc trapped in a:owner b:owner ok - err -
  unwind { a b }
Here: fault
end
""")
        report = self.show("trapped", "--expanded", "--json")
        self.assertTrue(report["may_fault"])
        steps = report["steps"]
        self.assertCountEqual([steps["slots"][i]["name"] for i in steps["unwind"][0]], ["a", "b"])

    def test_repair_hint_finds_the_selected_private_declaration(self):
        self.source.write_text("""fn hidden(n:word):word => n
pub fn broken(n:word):word => missing(n)
""")
        error = self.show("lib.vive#hidden", status=2)
        command = shlex.split(error.splitlines()[-1].split("try ", 1)[1])
        self.assertEqual(command[:2], ["vive", "show"])
        out = StringIO()
        with redirect_stdout(out):
            self.assertEqual(main(command[2:] + ["--json"]), 0)
        report = json.loads(out.getvalue())
        self.assertFalse(report["checked"])
        row, = report["declarations"]
        self.assertEqual((row["name"], row["public"]), ("hidden", False))
        self.assertEqual(Path(row["declaration"]["file"]), self.source.resolve())

    def test_rejected_admission_is_not_a_checked_result(self):
        self.source.write_text("pub fn broken(n:word):word => missing(n)\n")
        self.assertIn("missing", json.loads(self.show("broken", "--json", status=2))["message"])
        self.assertIn("vive show broken --declared --project", self.show("broken", status=2))

    def test_callers_include_only_reachable_provider_workers(self):
        rates = self.root / "rates"
        rates.mkdir()
        (rates / "vive.toml").write_text('[package]\nlanguage="1"\nname="rates"\nversion="1"\n')
        (rates / "lib.vive").write_text("pub fn price(x:word):word => x\n"
                                        "pub fn rate<T>(x:T):T => x\n"
                                        "pub fn buy(x:word):word => price(rate(x))\n"
                                        "pub fn sell(x:word):word => price(word(rate(u8(x))))\n")
        with (self.root / "vive.toml").open("a") as manifest:
            manifest.write('[dependencies]\nrates="rates"\n')
        self.source.write_text("pub import rates (price, buy as purchase, rate)\n")
        archive = self.root / "facade.vpkg"
        subprocess.check_output([sys.executable, "-B", "-m", "core.tools.packages.build",
                                 "pack", self.root, "--cache", self.root / "cache", "--body", "*", "-o", archive],
                                cwd=Path(__file__).resolve().parents[3])
        for project in (self.root, archive):
            report = self.show("price", "--callers", "--json", project=project)
            caller, = report["callers"]
            self.assertEqual(caller["procedure"], "rates@1/lib.vive::buy")
            site, = caller["calls"]
            self.assertEqual(site["callee"], "rates@1/lib.vive::price")
            expanded = self.show("rate", "--expanded", "--json", project=project)
            self.assertEqual(expanded["specializations"]["applications"],
                             [dict(caller=caller["procedure"], types=["word"])])
            error = json.loads(self.show("sell", "--json", project=project, status=2))
            self.assertEqual(error["message"], "unknown package procedure 'sell'")
