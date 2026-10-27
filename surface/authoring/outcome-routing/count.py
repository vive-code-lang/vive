#!/usr/bin/env python3
"""Count complete unimplemented outcome sketches without claiming execution."""
import argparse
import json
from pathlib import Path
import re
import subprocess

import tiktoken

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
NESTED = HERE.parent/'resources/nested'
SURFACE = {
    'nested': NESTED/'inferred.vive',
    'three-causes': ROOT/'surface/tests/structured/three-causes/program.vive',
}
CORE_COUNTS = ROOT/'docs/spec/results/surface-nested-helper-counts.json'
FORWARD_COUNTS = ROOT/'docs/spec/results/surface-static-forwarding-counts.json'
COMBINE = re.compile(r'(?ms)^combine\(.*?^}\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    forward_counts = json.loads(FORWARD_COUNTS.read_text())
    core = NESTED/'core-helper.vive'
    provider = ROOT/'surface/tests/resources/nested/library.vive'
    paths = sorted({*HERE.glob('*.txt'), HERE/'count.py', HERE/'PROTOCOL.md',
        *SURFACE.values(), core, provider, CORE_COUNTS, FORWARD_COUNTS})
    relative = [p.relative_to(ROOT).as_posix() for p in paths]
    subprocess.check_output(['git','ls-files','--error-unmatch','--',*relative],cwd=ROOT)
    assert subprocess.run(['git','diff','--quiet','HEAD','--',*relative],cwd=ROOT).returncode == 0
    commit = subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    sources = {}
    for workload,path in SURFACE.items():
        source = path.read_text(); matches = list(COMBINE.finditer(source)); assert len(matches)==1
        sources[workload] = {'existing':source}
        for mechanism in ('expression','policy'):
            replacement = (HERE/f'{workload}-{mechanism}.txt').read_text()
            sources[workload][mechanism] = COMBINE.sub(lambda _:replacement,source)
    # These inputs match previously executed treatments. Sketches do not inherit
    # their behavioral qualification merely because surrounding source is equal.
    qualifications = {
        'nested_surface':'5486dd65', 'nested_core':'4f458f95',
        'provider':'4f458f95', 'three_causes_control':'e7eda420',
    }
    for name,path in (('nested_surface',SURFACE['nested']),('nested_core',core),
                      ('provider',provider),('three_causes_control',SURFACE['three-causes'])):
        assert path.read_bytes() == subprocess.check_output(
            ['git','show',qualifications[name]+':'+path.relative_to(ROOT).as_posix()],cwd=ROOT)
    counts = {}
    for name in ('cl100k_base','o200k_base'):
        enc = tiktoken.get_encoding(name)
        tokens = lambda source:len(enc.encode(source,disallowed_special=()))
        controls = {key:tokens(path.read_text()) for key,path in {'core':core,'provider':provider}.items()}
        assert controls['core']==638 and controls['provider']=={'cl100k_base':319,'o200k_base':315}[name]
        rows = {}
        for workload,arms in sources.items():
            source = {key:tokens(text) for key,text in arms.items()}
            row = dict(complete_source_tokens=source,
                ratios_to_existing_surface={key:value/source['existing'] for key,value in source.items()},
                incremental_teaching_tokens={key:tokens((HERE/(key+'-card.txt')).read_text())
                                             for key in ('expression','policy')})
            if workload=='nested':
                row.update(core_control_tokens=controls['core'], provider_tokens=controls['provider'],
                    client_core_ratios={key:value/controls['core'] for key,value in source.items()},
                    provider_inclusive_core_ratios={key:(value+controls['provider'])/
                        (controls['core']+controls['provider']) for key,value in source.items()},
                    maximum_client_tokens_for_provider_inclusive_2x=(controls['core']-controls['provider'])/2)
            rows[workload]=row
        # Keep the old 39-token-wrapper ceiling intact; this is a new conditional
        # bound using the qualified 16-token static-forwarding clients instead.
        bounds=[]
        for row in forward_counts['source_counts'][name]:
            arm=row['arms']['direct-name']; n=row['clients']
            setup=arm['shared_tokens']; wrappers=arm['unique_project_tokens']-setup
            strongest=row['strongest_core']['unique_project_tokens']
            assert wrappers==16*n
            bounds.append(dict(clients=n, wrappers=wrappers, actual_shared_policy=setup,
                strongest_core=strongest, hypothetical_free_policy_ratio=wrappers/strongest))
        counts[name]=dict(workloads=rows, conditional_forwarding_bounds=bounds)
    assert commit == subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert subprocess.run(['git','diff','--quiet','HEAD','--',*relative],cwd=ROOT).returncode == 0
    report=dict(status='unimplemented-source-screen', counting_source=commit,
        inputs=relative, tracked_inputs_clean=True, tokenizer='tiktoken '+tiktoken.__version__,
        sources=sources, counts=counts, control_source_identity=qualifications,
        control_evidence=[CORE_COUNTS.relative_to(ROOT).as_posix(),
                          FORWARD_COUNTS.relative_to(ROOT).as_posix()],
        limits=['No candidate has parsed, type checked or executed; same surrounding source is not equivalence.',
            'Three-cause rows compare Surface only; no handwritten Core denominator is provided for that complete file.',
            'Nested input is the qualified minimized/inferred control; the same Core provider is counted once.',
            'Teaching cards are incremental new-mechanism instructions, not complete capability-matched language lessons.',
            'Both candidates preserve the full existing sum declarations in their counted text.',
            'Free-policy bounds are conditional arithmetic, not an achievable candidate or product result.',
            'Visible development fixtures; no whole-agent, native-size, performance or general-equivalence result.'],
        minimum_gate_established=False)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(counts,indent=2))


if __name__=='__main__': main()
