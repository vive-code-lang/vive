"""Count unmodified source files independently with both project tokenizers."""
import json
from pathlib import Path

import tiktoken

HERE=Path(__file__).resolve().parent
GROUPS={"checked_container":["container.vive","mux.vive"],
        "native_stream_and_command":["aiff.h","stream.c","command.c"],
        "probe_projection":["probe.c"],
        "build_qualification_and_timing":["build.py","check.py","bench.py"]}


if __name__=="__main__":
    counts={}
    encoders=[tiktoken.get_encoding(name) for name in ("o200k_base","cl100k_base")]
    for group,files in GROUPS.items():
        rows={}
        for filename in files:
            raw=(HERE/filename).read_bytes();source=raw.decode("utf-8")
            rows[filename]={"bytes":len(raw),"lines":len(source.splitlines()),
                            **{enc.name:len(enc.encode_ordinary(source)) for enc in encoders}}
        counts[group]={"files":rows,"total":{key:sum(row[key] for row in rows.values()) for key in next(iter(rows.values()))}}
    print(json.dumps({"tiktoken":tiktoken.__version__,"method":"Encode each full UTF-8 file; sum counts within each group.",
                      "independent_authoring_trial":False,"groups":counts},indent=2))
