from datetime import datetime,timezone
import json,sys
from pathlib import Path
from importlib import import_module
root=Path('/tmp/xatu-fifo-release');core=root/'current/core';out=root/'timing'
sys.path.insert(0,str(core))
from bench.algorithms.measure import measure
digest=import_module('bench.compare-fifo.measure').digest
cases=[(k,m) for k in ('fifo_words','fifo_owners') for m in range(4)]
env=json.loads((out/'environment.json').read_text())
env['prepare_end_utc']=env['run_end_utc']
env.update(cpu=30,cpu_model=next(l.split(':',1)[1].strip() for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('model name')),blocks=24,target_ms=180,timing_start_utc=datetime.now(timezone.utc).isoformat())
measure(out,30,cases,digest,repeats=4,apps=('vive','rust','cpp','ring'),target_ms=180)
env['run_end_utc']=datetime.now(timezone.utc).isoformat()
(out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')
