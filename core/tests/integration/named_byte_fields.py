"""Check source-only named byte fields through the native exporter and declaration query."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

CORE = Path(__file__).resolve().parents[2]
TOOLS = CORE / ".lake/build/bin"
DECL = "bytefields Packet 7 first:u16be@1 last:u24le@4"
PLAIN = """pub proc update in view:mutbytes a:word b:word ok = err =
  bytes.write view 1 u16be a ?
second: bytes.write view 4 u24le b ?
  return ok
end
"""


def invoke(name, *args, error=None):
    job = subprocess.run([TOOLS / name, *args], capture_output=True)
    if error is None:
        assert job.returncode == 0, job.stderr.decode()
        return job.stdout
    assert job.returncode and not job.stdout and error in job.stderr.decode(), (error, job)
    if name == "declarations":
        assert job.returncode == 65, job
    return job.stderr


def main():
    with TemporaryDirectory() as directory:
        root = Path(directory)
        source = root / "caller.vive"
        catalog = root / "fields.vive"
        source.write_text(PLAIN)
        original = invoke("nativeC", "export", source, "update", "vive_update")
        ordinary = json.loads(invoke("declarations", source))
        assert "byteLayouts" not in ordinary
        named = ('pub import "fields.vive" (Packet as Wire)\n' +
                 PLAIN.replace("1 u16be", "Wire.first").replace("4 u24le", "fields.Packet.last"))
        source.write_text(named)
        catalog.write_text("pub " + DECL + "\n")
        assert invoke("nativeC", "export", source, "update", "vive_update") == original
        fields = [
            {"name": "first", "offsetBytes": 1, "widthBytes": 2, "byteOrder": "big", "layout": "u16be"},
            {"name": "last", "offsetBytes": 4, "widthBytes": 3, "byteOrder": "little", "layout": "u24le"},
        ]
        for flags, names in [([], ["Wire"]), (["--within"], ["Wire", "fields.Packet"])]:
            result = json.loads(invoke("declarations", *flags, source))
            assert result.pop("byteLayouts") == [dict(name=n, sizeBytes=7, fields=fields) for n in names]
            assert result == ordinary
        (root / "tail.vive").write_text("pub bytefields Packet 7 last:u24le@4\n")
        source.write_text('import "tail.vive"\n' + named.replace("fields.Packet.last", "tail.Packet.last"))
        assert invoke("nativeC", "export", source, "update", "vive_update") == original
        # Both the maximum representable extent and a gap before the last byte are legal.
        catalog.write_text("pub " + DECL + "\npub bytefields Limit 18446744073709551615 last:u8@18446744073709551614 first:u16le@0\n")
        source.write_text(named.replace("(Packet as Wire)", "(Packet as Wire, Limit)"))
        limit = json.loads(invoke("declarations", source))["byteLayouts"][1]
        assert limit["sizeBytes"] == (1 << 64) - 1
        assert [(f["name"], f["offsetBytes"], f["byteOrder"]) for f in limit["fields"]] == [
            ("last", (1 << 64) - 2, None), ("first", 0, "little"),
        ]
        invalid = [
            ("bytefields Packet 7", "empty byte layout 'Packet'"),
            ("bytefields Packet 7 malformed", "expected field:layout@offset"),
            ("bytefields Packet 7 first:u16be", "expected layout@offset"),
            ("bytefields Packet 7 first:u12le@1", "unknown byte layout 'u12le'"),
            ("bytefields Packet 7 first:u8@0 first:u8@1", "duplicate byte field 'Packet.first'"),
            ("bytefields Packet 7 extent:u8@1", "'extent' names the total byte length"),
            ("bytefields Packet 7 first:u16be@1 last:u8@2", "overlapping byte fields"),
            ("bytefields Packet 7 first:u16be@6", "extends beyond byte 7"),
            ("bytefields Packet 18446744073709551615 first:u16be@18446744073709551614", "extends beyond byte"),
            ("bytefields Packet 18446744073709551616 first:u8@0", "word literal '18446744073709551616' is out of range"),
            (DECL + "\n" + DECL, "duplicate byte layout"),
            ("type Packet = word\n" + DECL, "byte layout 'Packet' shares its name with a type"),
            (DECL + "\nbytefields Unused 2 outside:u24be@0", "extends beyond byte 2"),
        ]
        source.write_text(named)
        for text, error in invalid:
            catalog.write_text("pub " + text + "\n")
            invoke("declarations", source, error=error)
            invoke("nativeC", "export", source, "update", "vive_update", error=error)
        catalog.write_text("pub " + DECL + "\n")
        mistakes = [
            (named.replace("Wire.first", "Wire.typo"), "unknown byte field 'Wire.typo'"),
            (named.replace("Wire.first", "Packet.first"), "unknown byte layout 'Packet'"),
            (named.replace("view:mutbytes", "view:bytes"), "expected mutbytes, found bytes"),
            (named.replace("  bytes.write", "  le a Other.extent ?\n  bytes.write", 1), "unknown byte layout 'Other'"),
        ]
        for text, error in mistakes:
            source.write_text(text)
            invoke("declarations", source, error=error)
        subprocess.run(["lake", "env", "lean", "--run", Path(__file__).with_suffix(".lean")], cwd=CORE, check=True)
        print(f"named byte fields: imported query and Clang-source equality, {len(invalid) + len(mistakes)} refusals")


if __name__ == "__main__":
    main()
