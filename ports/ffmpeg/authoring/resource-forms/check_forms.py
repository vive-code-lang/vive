"""Exercise ordinary checked expansion and both exit signatures on the real source controls."""
from pathlib import Path
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from forms import contracts, expand

W = Path(os.getenv('VIVE_STUDY_PATH', HERE.parent))
FORMS = contracts((HERE/'forms.txt').read_text())
EXTENDED = FORMS | contracts((HERE/'retaining-control.txt').read_text())
RESULTS = {}


def refuse(name, source, cause):
    try:
        expand(source, FORMS)
    except ValueError as exc:
        assert cause in str(exc), (name, str(exc))
        RESULTS[name] = str(exc)
    else:
        raise AssertionError(name)


for stage in (W, W/'current-source'):
    for program, module in [('remux','mux'),('transcode','media')]:
        d = stage/program/'bindings'
        ordinary = expand((d/'authored.vive').read_text(),FORMS)
        assert ordinary == (d/(module+'.vive')).read_text(), (stage,program)
        RESULTS[str(d.relative_to(W))] = 'byte-identical ordinary checked source produced by the published sketch and the data-defined library'

resource = 'import storage\nresource File h:word\n'
retaining = 'private foreign trusted nounwind proc close c study_close in word:word ok - err word\n'
attempt = 'consume finish h:File via close\n'
refuse('retaining_refusal_cannot_match_consume',resource+retaining+attempt,'both return shapes')
refuse('imported_resource_has_no_local_construction_authority',retaining+attempt,'resource must')
refuse('imported_leaf_is_not_a_local_host_declaration',resource+attempt,'private local nounwind')
refuse('multi_owner_cannot_match_unary_resource',resource.replace('h:word','h:word other:word')+retaining+attempt,'resource must')
refuse('constructor_cannot_abandon_failure_result',resource+'private foreign trusted nounwind proc open c study_open in h?:word ok h err h\nacquire make f?:File via open','both return shapes')

# The extra fixture uses a distinct library-defined normal-exit policy, with the same engine and no new instructions.
source = expand(resource+retaining+'try_consume finish h:File via close\n',EXTENDED)
assert 'locals h_:word' in source and 'pack h h_' in source
out = W/'library/retaining-template.vive'
out.write_text(source)
tool = Path(os.getenv('VIVE_STUDY_BUILD',W/'current-compiler/core/.lake/build'))/'bin/vive'
good = subprocess.run([tool,'check',out],capture_output=True,text=True,check=True)
RESULTS['independent_retaining_policy'] = good.stdout.strip()
out.write_text(source + 'proc reuse in f:File ok - err f\n  call finish f -> done retry\nretry: call finish f -> done retained\nretained: return err\ndone: return ok\nend\n')
good = subprocess.run([tool,'check',out],capture_output=True,text=True,check=True)
RESULTS['retry_on_refusal_uses_the_restored_owner'] = good.stdout.strip()
out.write_text(source + 'proc reuse in f:File ok - err f\n  call finish f -> done retry\nretry: return err\ndone: call finish f -> done retry\nend\n')
bad = subprocess.run([tool,'check',out],capture_output=True,text=True)
assert bad.returncode == 1 and 'not definitely live' in bad.stderr,(bad.returncode,bad.stderr)
RESULTS['retry_after_consumption_rejected'] = bad.stderr.strip().replace(str(out),out.name)
(Path(os.getenv('VIVE_STUDY_TEMPLATE_RECEIPT',HERE/'template-controls.json'))).write_text(json.dumps(RESULTS,indent=2)+'\n')
