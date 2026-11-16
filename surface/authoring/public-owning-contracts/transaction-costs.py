"""Offline, uncached command-transaction proxy from retained tooling receipts.

Recorded argv is not an AI/MCP request. Captured stdout/stderr are counted
verbatim; body-file contents are a separately disclosed retained-file proxy.
No frontend, native program, formatter or qualification command is executed.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import tiktoken
import tiktoken.load

ROOT = Path(__file__).resolve().parents[3]
ENCODINGS = ('cl100k_base','o200k_base')


def require(value, message):
    if not value:
        raise ValueError(message)


def pair(text):
    name, separator, path = text.partition('=')
    if not separator or not name or not path:
        raise argparse.ArgumentTypeError('use NAME=/absolute/path')
    return name, Path(path)


def serialized(value):
    return json.dumps(value,separators=(',',':'),ensure_ascii=False)


def option(argv, key):
    try:
        return argv[argv.index(key)+1]
    except (ValueError,IndexError):
        return None


def operation(argv):
    for i, word in enumerate(argv):
        path = Path(word)
        if path.name == 'vive' and path.parent.name == 'surface':
            return argv[i+1:]
    return []


def category(argv, result):
    op = operation(argv)
    if op[:1] == ['api']:
        return 'public_cli_proxy','api'
    if op[:2] == ['edit','inspect']:
        return 'public_cli_proxy','inspect'
    if op[:2] == ['edit','apply']:
        try:
            stale = json.loads(result['stderr']).get('code') == 'E_STALE'
        except (ValueError,AttributeError):
            stale = False
        return 'public_cli_proxy',('apply_stale' if stale else
            'apply_success' if result['exit'] == 0 else 'apply_error')
    if op[:1] == ['emit-core-export']:
        return 'harness_proxy_not_agent_wire','surface_emission'
    executable = Path(argv[0]).name
    if executable == 'nativeC':
        return 'harness_proxy_not_agent_wire','generated_native'
    if executable in ('cc','gcc','clang') or executable.startswith(('gcc-','clang-')):
        return 'harness_proxy_not_agent_wire','compiler_setup'
    if executable.startswith('native'):
        return 'harness_proxy_not_agent_wire','native_execution'
    return 'harness_proxy_not_agent_wire','other_validation_or_setup'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--receipt',type=pair,action='append',required=True,
                        help='repeat NAME=/absolute/report.json; include failed attempts too')
    parser.add_argument('--body',type=pair,action='append',default=[],
                        help='optional relocated retained body artifact NAME=/absolute/body.vive')
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--revision',required=True)
    parser.add_argument('--path-view',choices=('retained-normalized',),required=True,
                        help='declare retained normalized path bytes; no original-path reconstruction')
    args = parser.parse_args()
    require(args.output.is_absolute(), 'absolute output required')
    require(not args.output.exists(), 'fresh output required')
    revision = subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    expected = subprocess.check_output(['git','rev-parse',args.revision],cwd=ROOT,text=True).strip()
    require(revision == expected,'HEAD differs')
    require(tiktoken.__version__ == '0.12.0','tiktoken 0.12.0 required')
    # read_file_cached may use existing BPE cache entries; any cache miss fails
    # instead of downloading tokenizer data or silently changing the tokenizer.
    def offline_only(*_args, **_kwargs):
        raise RuntimeError('uncached tokenizer data; external fetching refused')
    tiktoken.load.read_file = offline_only
    encoders = {name:tiktoken.get_encoding(name) for name in ENCODINGS}
    receipts = dict(args.receipt)
    require(len(receipts) == len(args.receipt),'duplicate receipt names')
    bodies = dict(args.body)
    require(len(bodies) == len(args.body) and set(bodies) <= set(receipts),'invalid body overrides')
    result = dict(status='counted-command-proxy',revision=revision,
        path_view=args.path_view,path_provenance='caller-declared retained normalized text, counted exactly as supplied; no checkout/private-tool prefixes reconstructed',
        tokenizer='tiktoken '+tiktoken.__version__,receipts=[],rows=[],totals={})

    def measure(text):
        data = text.encode('utf-8')
        return dict(bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),
                    tokens={name:len(enc.encode(text,disallowed_special=())) for name,enc in encoders.items()})

    for name,path in receipts.items():
        require(path.is_absolute(),'absolute receipt paths required')
        raw = path.read_bytes()
        receipt = json.loads(raw)
        commands = receipt['commands']
        body_paths = {option(row['argv'],'--body-file') for row in commands
                      if operation(row['argv'])[:2] == ['edit','apply']}
        if name in bodies:
            require(bodies[name].is_absolute(),'absolute body override required')
            require(len(body_paths) == 1 and None not in body_paths,
                    'one override requires exactly one recorded body-file identity')
        result['receipts'].append(dict(name=name,path=str(path),sha256=hashlib.sha256(raw).hexdigest(),
            execution_revision=receipt.get('revision'),status=receipt.get('status'),commands=len(commands),
            selection='all recorded commands, including expected/unexpected failures; no deduplication'))
        for index,command in enumerate(commands,1):
            argv = command['argv']
            require(isinstance(argv,list) and argv and all(isinstance(x,str) for x in argv),'invalid argv')
            require(type(command['exit']) is int,'missing actual exit')
            require(all(isinstance(command[channel],str) for channel in ('stdout','stderr')),'missing captured channel')
            lane,phase = category(argv,command)
            parts = dict(argv_compact_json_proxy=measure(serialized(argv)),
                captured_stdout=measure(command['stdout']),captured_stderr=measure(command['stderr']))
            row = dict(receipt=name,index=index,label=command.get('label'),lane=lane,phase=phase,
                argv=argv,exit=command['exit'],expected_exit=command.get('expected'),parts=parts)
            if operation(argv)[:2] == ['edit','apply']:
                original = option(argv,'--body-file')
                # Recorded argv is measured data, never filesystem authority.
                # Old temporary files may still exist on the producing host.
                retained = bodies.get(name)
                if retained is not None and retained.is_file():
                    text = retained.read_bytes().decode('utf-8')
                    parts['body_attachment_proxy'] = measure(text)
                    row['body_evidence'] = dict(recorded_path=original,retained_path=str(retained),
                        provenance='retained-file proxy, not an execution-time per-attempt attachment capture',
                        charged='this entire body on this attempt; repeated for every apply',
                        matches_reported_final_inspection_body=(text == receipt.get('inspect_after',{}).get('body')))
                else:
                    parts['body_attachment_proxy'] = None
                    row['body_evidence'] = dict(recorded_path=original,status='missing; unknown cost, not zero')
            row['known_proxy_subtotal'] = {encoding:sum(part['tokens'][encoding] for part in parts.values()
                if part is not None) for encoding in ENCODINGS}
            row['missing_parts'] = [key for key,value in parts.items() if value is None]
            result['rows'].append(row)

    for encoding in ENCODINGS:
        lanes = {}
        for row in result['rows']:
            lane = lanes.setdefault(row['lane'],dict(commands=0,nonzero_exits=0,missing_body_payloads=0,
                known_uncached_proxy_subtotal=0,parts={},phases={}))
            lane['commands'] += 1
            lane['nonzero_exits'] += row['exit'] != 0
            lane['missing_body_payloads'] += bool(row['missing_parts'])
            lane['known_uncached_proxy_subtotal'] += row['known_proxy_subtotal'][encoding]
            phase = lane['phases'].setdefault(row['phase'],dict(commands=0,known_uncached_proxy_subtotal=0))
            phase['commands'] += 1
            phase['known_uncached_proxy_subtotal'] += row['known_proxy_subtotal'][encoding]
            for key,part in row['parts'].items():
                if part is not None:
                    lane['parts'][key] = lane['parts'].get(key,0)+part['tokens'][encoding]
        result['totals'][encoding] = lanes
    result['limits'] = [
        'This is a recorded CLI command proxy, not actual agent/MCP wire, a new protocol, or a whole-agent cost result.',
        'Request proxy is compact JSON of retained normalized argv/revisions, counted as supplied. Retention substituted checkout/private-tool prefixes; these counts cannot reproduce original historical path lengths. Actual shell quoting, tool schemas, envelopes, roles and transport framing were not captured.',
        'Exact recorded stdout/stderr text is counted per command without JSON reformatting. The report parser already decodes captured text; original pre-decoding byte streams are unavailable.',
        'Only explicit --body evidence locations are read; recorded argv paths are never opened. Evidence paths are not substituted into counted argv. Each apply charges its full retained body artifact again. Execution-time attachment contents/digests and the separate body-file writing tool exchange were not captured; final-inspection equality does not prove every earlier attachment was identical.',
        'Missing body payloads remain unknown. Known proxy subtotals are not complete transaction costs, even when all retained bodies exist.',
        'All requests/replies/errors are repeated uncached; identical API requests, cold contexts, stale attempts and setup commands receive no inferred discount.',
        'Only command stdout/stderr is reply text. Top-level report API/context/native summaries and the full internal report are not additional visible messages and are not counted again.',
        'Generation, compiler setup, grant refusals and native execution receipts are a separate harness proxy lane; generated C and actor telemetry were not necessarily visible to an agent.',
        'Initial fixture/private-source/provider reads, instructions, semantics, teaching, intent, reasoning, earlier omitted attempts, actual cache behavior and private support setup are unobserved, not zero-cost.',
        'Source snapshot and provider-bound edit-inspect context have different semantics; existing structured/source/auto context formats are not compared or declared interchangeable.',
        'No equally qualified Core normal-edit workflow exists here. There is no Surface/Core ratio, native deployment comparison, minimum2x or full task-cost claim.',
        'These user-supplied receipts are a selected observed subset; pass or failure status is preserved, not a certificate that all prior attempts were supplied.',
    ]
    require(subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip() == revision,'HEAD changed')
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with args.output.open('x') as stream:
        stream.write(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],totals=result['totals']),indent=2))


if __name__ == '__main__':
    main()
