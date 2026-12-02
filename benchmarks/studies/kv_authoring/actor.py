"""Isolated Codex submissions and provider-reported token accounting."""
import json
import subprocess
import tempfile
import time

from .fixture import HERE

TASK = (HERE / "task.md").read_text()
OWNERS = {"network": ("wire", "service"), "storage": ("journal", "index")}
STRING = dict(type="string")


def obj(**fields):
    return dict(type="object", properties=fields, required=list(fields), additionalProperties=False)


AUTHOR = obj(edits=dict(type="array", items=obj(path=STRING, before=STRING, after=STRING)),
             handoff=STRING)
REVIEWER = obj(findings=dict(type="array", items=STRING))


def prompt(role, sources, feedback):
    if role == "review":
        duty = ("Review the candidate against the task. Report concrete correctness, "
                "durability or integration defects with locations. Return an empty list if none.")
    else:
        duty = ("Implement the task. Each edit replaces one unique nonempty literal 'before' "
                "with 'after' in 'path', in order. Keep anchors short. Include a brief handoff.")
        if role in OWNERS:
            duty += (f" Own only {' and '.join(OWNERS[role])}. Another author owns the other two "
                     "packages concurrently. Preserve the interface between the two groups.")
    files = "\n".join(f"--- {path} ---\n{text}" for path, text in sources.items())
    return f"Use only this prompt. Do not call any tools.\n{TASK}\n{duty}\n\n{files}\n{feedback}"


def integrate(sources, role, edits):
    """Apply one author's proposal atomically against their assigned files."""
    candidate = sources.copy()
    for edit in edits:
        path, before = edit["path"], edit["before"]
        if path not in sources or (role in OWNERS and path.split("/")[0] not in OWNERS[role]):
            raise ValueError(f"{role} does not own {path}")
        if not before or candidate[path].count(before) != 1:
            raise ValueError(f"{path}: expected a unique occurrence of {before!r}")
        candidate[path] = candidate[path].replace(before, edit["after"], 1)
    return candidate


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def read_events(path):
    usage, answer, tools = None, None, []
    for line in path.read_text().splitlines():
        event = json.loads(line)
        if event["type"] == "turn.completed":
            usage = event["usage"]
        if event["type"] == "item.completed":
            item = event["item"]
            if item["type"] == "agent_message":
                answer = item["text"]
            elif item["type"] != "reasoning":
                tools.append(item["type"])
    return usage, answer, tools


def ask(args, role, sources, feedback, directory):
    directory.mkdir()
    request = prompt(role, sources, feedback)
    schema = directory / "response.json"
    save(schema, REVIEWER if role == "review" else AUTHOR)
    (directory / "prompt.txt").write_text(request)
    cmd = ["codex", "exec", "--ephemeral", "--ignore-user-config", "--sandbox", "read-only",
           "--skip-git-repo-check", "--json", "--output-schema", str(schema),
           "-c", 'web_search="disabled"', "-c", "project_doc_max_bytes=0",
           "-m", args.model, "-c", f'model_reasoning_effort="{args.effort}"']
    for feature in ("shell_tool", "apps", "plugins", "memories", "hooks", "multi_agent", "multi_agent_v2"):
        cmd.extend(("--disable", feature))
    save(directory / "command.json", cmd)
    events = directory / "events.jsonl"
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as empty, events.open("w") as out, (directory/"stderr").open("w") as err:
        proc = subprocess.run([*cmd, "-"], cwd=empty, input=request, text=True, stdout=out, stderr=err)
    row = dict(role=role, exit=proc.returncode, seconds=time.monotonic()-start, tokens=None)
    try:
        usage, answer, tools = read_events(events)
        if usage:
            row.update(usage=usage, tokens=usage["input_tokens"] + usage["output_tokens"])
        if proc.returncode or not row["tokens"] or not answer or tools:
            raise ValueError(f"exit {proc.returncode}, tokens {row['tokens']}, tools {tools}")
        row["answer"] = json.loads(answer)
    except (ValueError, KeyError) as exc:
        row["error"] = str(exc)
    save(directory / "result.json", row)
    return row
