"""Recount the original complete procedures used to evaluate scalar call inputs."""
import json
from pathlib import Path
import re
import subprocess

from .common import ROOT


def run(out, args):
    import tiktoken

    encodings = {name: tiktoken.get_encoding(name) for name in ("o200k_base", "cl100k_base")}
    manifest = Path(__file__).with_name("scalar_inputs") / "forms.json"
    observations = []
    for case in json.loads(manifest.read_text()):
        name = case["procedure"]
        pattern = rf"(?ms)^(?:(?:private|public) )?proc {re.escape(name)}\b.*?^end\n"
        for label, form in case["forms"].items():
            if "revision" in form:
                ref = f"{form['revision']}:{form['path']}"
                source = subprocess.check_output(["git", "-C", ROOT, "show", ref], text=True)
            else:
                source = (ROOT / form["path"]).read_text()
            procedure = re.search(pattern, source).group()
            tokens = {key: len(encoding.encode(procedure)) for key, encoding in encodings.items()}
            if tokens != form["original_tokens"]:
                raise ValueError(f"{name} {label} token counts differ from the retained observation")
            observations.append(dict(family=case["family"], procedure=name, form=label,
                                     source_bytes=len(procedure.encode()), tokens=tokens))
    return dict(tokenizer=tiktoken.__version__, model_calls=0, observations=observations)
