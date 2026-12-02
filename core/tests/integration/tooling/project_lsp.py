"""Navigate a shared contract to its implementation and check unsaved changes."""
from io import BytesIO
from pathlib import Path
import shutil
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lsp import SERVER, HERE, at, message, replies


def main(project):
    shutil.copytree(HERE.parent / "packages/mixed", project)

    def doc(name):
        return {"uri": (project / (name + ".vive")).as_uri()}

    def open_file(name, text=None):
        text = text or (project / (name + ".vive")).read_text()
        return message("textDocument/didOpen", {"textDocument": {**doc(name), "languageId": "vive", "text": text, "version": 1}})

    def ask(id, request, file, line, column):
        return message("textDocument/" + request, {"textDocument": doc(file), "position": at(line, column)}, id)

    reader = (project / "reader.vive").read_text()
    stream = [
        message("initialize", {"capabilities": {}}, 1), message("initialized", {}),
        open_file("client"), open_file("policy"),
        ask(2, "definition", "client", 1, 15),
        ask(3, "definition", "policy", 2, 12),
        ask(4, "signatureHelp", "policy", 2, 22),
        ask(5, "hover", "policy", 3, 34),
        message("vive/checkBodyEdit", {
            "textDocument": {**doc("policy"), "version": 1}, "entry": "valid", "text": "{ return false; }",
        }, 6),
        message("vive/inspect", {
            "textDocument": {**doc("client"), "version": 1}, "entry": "accept", "position": at(1, 2),
            "trials": ["call packet.valid input index answer ?", "call packet.valid input missing answer ?"],
        }, 9),
        open_file("reader", reader.replace("input index u32le", "input missing u32le")),
        message("textDocument/didClose", {"textDocument": doc("reader")}),
        ask(7, "definition", "policy", 2, 12),
        message("shutdown", id=8), message("exit"),
    ]
    proc = subprocess.run([SERVER, "--project", project], input=b"".join(stream), capture_output=True)
    assert proc.returncode == 0, proc.stderr
    messages = list(replies(BytesIO(proc.stdout)))
    assert not [m for m in messages if "error" in m], messages
    values = {m["id"]: m["result"] for m in messages if "id" in m}
    assert values[2]["uri"] == doc("policy")["uri"] and values[2]["range"]["start"] == at(1, 11), values[2]
    assert values[3]["uri"] == doc("reader")["uri"] and values[3]["range"]["start"] == at(0, 11), values[3]
    assert "Read" in values[4]["signatures"][0]["label"] and values[4]["activeParameter"] == 1, values[4]
    assert "Word" in values[5]["contents"]["value"] and "mixed_" not in values[5]["contents"]["value"], values[5]
    assert values[6]["documentChanges"][0]["edits"][0]["newText"] == "{ return false; }"
    admitted, rejected = values[9]["trials"]
    assert admitted["admitted"] and admitted["calls"][0]["bindings"][1]["actual"] == "index", admitted
    assert not rejected["admitted"] and "missing" in rejected["reason"], rejected
    assert values[7] == values[3], values[7]
    reports = [m["params"] for m in messages if m.get("method") == "textDocument/publishDiagnostics"]
    errors = [r for r in reports if r["diagnostics"]]
    assert all(r["uri"] == doc("reader")["uri"] for r in errors), errors
    assert "missing" in errors[0]["diagnostics"][0]["message"], errors
    assert not [r for r in reports if r["uri"] == doc("reader")["uri"]][-1]["diagnostics"], reports
    assert (project / "reader.vive").read_text() == reader
    print("Mixed project LSP signatures, cross-file definitions and overlay diagnostics passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp).resolve() / "sample")
