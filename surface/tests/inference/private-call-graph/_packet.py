"""Frozen private-call packet validation shared by its two test receivers."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
EBML=ROOT/'surface/tests/inference/private-package/ebml'


def require(value,message):
    if not value:raise ValueError(message)


def engine(name):
    spec=importlib.util.spec_from_file_location('private_call_graph_ebml_'+name,EBML/(name+'.py'))
    module=importlib.util.module_from_spec(spec);sys.modules[spec.name]=module;spec.loader.exec_module(module)
    return module


def option():
    parser=argparse.ArgumentParser(add_help=False)
    parser.add_argument('--packet-revision',required=True)
    args,remaining=parser.parse_known_args()
    require(re.fullmatch('[0-9a-f]{40}',args.packet_revision),'full frozen packet commit required')
    prefix=HERE.relative_to(ROOT).as_posix()+'/'
    paths=subprocess.check_output(['git','ls-tree','-r','--name-only',args.packet_revision,'--',prefix],cwd=ROOT,text=True).splitlines()
    require(paths and all(path.startswith(prefix) for path in paths),'exact frozen packet tree required')
    sys.argv=[sys.argv[0],*remaining]
    return args.packet_revision,tuple(path[len(prefix):] for path in paths)


def references():
    refs=json.loads((HERE/'ORIGINS.json').read_text())['references']
    for ref in refs.values():
        path=ref['path']
        require(path.startswith('surface/tests/inference/private-package/ebml/') and '..' not in Path(path).parts,'only original EBML fixture references are allowed')
    return [ROOT/ref['path'] for ref in refs.values()]


def validate_sources(here=HERE):
    require(Path(here).resolve()==HERE,'receiver is bound to its authored packet')
    origins=json.loads((HERE/'ORIGINS.json').read_text())
    for ref,path in zip(origins['references'].values(),references()):
        require(hashlib.sha256(path.read_bytes()).hexdigest()==ref['sha256'],'original EBML reference bytes differ: '+str(path))
        actual=subprocess.check_output(['git','rev-parse','HEAD:'+ref['path']],cwd=ROOT,text=True).strip()
        require(actual==ref['git_blob'],'original EBML Git object differs: '+ref['path'])
    hole=(HERE/'type-holes.vive').read_bytes();explicit=hole
    for name in ['ebml_width','width_step','width_route']:
        old=f'private fn {name}(byte, maximum, edit marker, edit width)\n'.encode()
        new=f'private fn {name}(byte:word, maximum:word, edit marker:word, edit width:word)\n'.encode()
        require(hole.count(old)==1,'three exact private hole headers required')
        explicit=explicit.replace(old,new,1)
    require(explicit==(HERE/'explicit.vive').read_bytes(),'typed control differs beyond the twelve header annotations')
    default=(HERE/'default.vive').read_bytes()
    require(default.count(b'places: word\n')==1 and default.replace(b'places: word\n',b'',1)==hole,'default control is exactly one declared word default')
    require((HERE/'CASES.json').read_bytes()==(EBML/'CASES.json').read_bytes(),'eight independent EBML literal histories must stay unchanged')
    require((HERE/'EBML-ORIGINS.json').read_bytes()==(EBML/'ORIGINS.json').read_bytes(),'original origin record must stay unchanged')
    header=b'private fn ebml_width(byte, maximum, edit marker, edit width)\n'
    leaf=hole.split(header,1)[1].split(b'\nprivate fn width_step',1)[0]
    original=(EBML/'type-holes.vive').read_bytes().split(header,1)[1].split(b'\nproc ',1)[0]
    require(leaf==original,'EBML leaf body/refusal prefixes differ')
    require(hole.count(b'  call width_route ')==4,'four physical caller anchors required')


def versions(original):
    validate_sources()
    require(original==(HERE/'type-holes.vive').read_bytes(),'mutation base differs')
    packet=json.loads((HERE/'MUTATIONS.json').read_text());result={'original':original}
    require(packet['schema']=='private-call-graph-cache-mutations-1','wrong mutation packet')
    for version in packet['versions']:
        require(version['from'] in result and version['id'] not in result,'ordered distinct literal mutations required')
        data=result[version['from']]
        for edit in version['edits']:
            old,new=edit['old'].encode(),edit['new'].encode();count=edit['count']
            require(data.count(old)==count and 0<edit.get('replacements',count)<=count,'literal mutation anchor/count differs')
            data=data.replace(old,new,edit.get('replacements',count))
        result[version['id']]=data
    return result


def steps():
    packet=json.loads((HERE/'MUTATIONS.json').read_text());rows=packet['steps']
    require(packet['expected']=={'commands':11,'accepted':7,'semantic_refusals':4},'eleven frozen admission steps required')
    require(len(rows)==11 and sum(row['exit']==0 for row in rows)==7 and sum(row['exit']==1 for row in rows)==4,'independent expected status counts differ')
    return rows
