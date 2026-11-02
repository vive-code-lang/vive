"""Replay all six registered audio framer treatments and original timeline failures from one restored origin."""
import gzip
import json
from pathlib import Path
import resource
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from grade import graphs,movies
from timeline import EXPRESSIONS

def replay(content,origin,output):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0));output.mkdir(exist_ok=True)
    root=content/origin
    film=content/'nellymoser.flv'
    fixed=root/'fixed';expected=json.loads((fixed/'result.json').read_text())
    base_graphs=base_movies=None
    result={}
    for variant in ('','-pad','-ready'):
        baseline=None
        for name in ('stock','checked'):
            arm=name+variant;d=fixed/arm
            rows=json.loads(json.dumps(graphs(d/'actor')))
            assert rows==json.loads(gzip.decompress((d/'graphs.json.gz').read_bytes())),arm
            rendered=movies(d/'ffmpeg',film)
            if baseline is None:baseline=rendered
            else:assert baseline==rendered
            if base_graphs is None:base_graphs,base_movies=rows,rendered
            changed=[i for i,(a,b) in enumerate(zip(base_graphs,rows,strict=True)) if a!=b]
            changed_films=[k for k in rendered if rendered[k]!=base_movies[k]]
            assert changed==expected[arm]['changed'] and changed_films==expected[arm]['changed_films']
            result[arm]=[len(rows),len(rendered),len(changed),len(changed_films)]
    original={}
    for role in ('upstream','stock','checked'):
        for mode in ('normal','fatal'):
            arm=role+'-'+mode;d=root/'timeline'/arm;outcomes=[]
            for exp in EXPRESSIONS:
                for route in ('file','pipe'):
                    key=exp+'-'+route
                    cmd=[d/'ffmpeg','-nostdin','-v','error','-filter_threads','1','-threads','1','-i',film if route=='file' else 'pipe:0','-map','0:a:0','-af',"asetnsamples=n=17:p=1:enable='"+exp+"'",'-threads','1','-c:a','pcm_s16le','-f','s16le','-']
                    run=subprocess.run(cmd,input=film.read_bytes() if route=='pipe' else None,capture_output=True,timeout=120)
                    assert run.stdout==(d/(key+'.pcm')).read_bytes(),(arm,key)
                    assert run.returncode==json.loads((root/'timeline/result.json').read_text())[arm]['movies'][key]['return'],(arm,key,run.returncode)
                    outcomes.append(run.returncode)
            original[arm]=outcomes
    report={'origin':origin,'graph_matrix':result,'timeline':original}
    (output/'result.json').write_text(json.dumps(report,indent=2)+'\n');print(origin,result,flush=True)

if __name__=='__main__':replay(Path(sys.argv[1]),sys.argv[2],Path(sys.argv[3]))
