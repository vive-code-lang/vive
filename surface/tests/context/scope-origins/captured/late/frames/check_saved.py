"""One-off stdlib saved-byte/encoding inspector; never execute retained source."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat
import sys

sys.dont_write_bytecode=True


def need(value,cause):
    if not value:raise ValueError(cause)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def read(path):
    need(path.resolve(strict=True)==path,'canonical file')
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_CLOEXEC|os.O_NOFOLLOW|os.O_NONBLOCK),'rb')as stream:
        before=os.fstat(stream.fileno());need(stat.S_ISREG(before.st_mode),'regular file')
        raw=stream.read(8*1024*1024+1);after=os.fstat(stream.fileno())
    fields=lambda s:(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode)
    need(fields(before)==fields(after)==fields(path.lstat())and len(raw)==before.st_size,'stable bounded read')
    return raw,format(stat.S_IMODE(before.st_mode),'04o')


def same(a,b):
    pending=[(a,b)]
    while pending:
        x,y=pending.pop();need(type(x)is type(y),'strict value type')
        if type(y)is dict:
            need(set(x)==set(y),'complete keys');pending.extend((x[k],y[k])for k in y)
        elif type(y)is list:
            need(len(x)==len(y),'complete list');pending.extend(zip(x,y))
        else:need(x==y,'exact value')


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--root',type=Path,required=True);p.add_argument('--manifest-blob',required=True)
    a=p.parse_args();root=a.root.absolute();need(root.resolve(strict=True)==root,'canonical selected root')
    raw,_=read(root/'manifest.json');need(blob(raw)==a.manifest_blob,'externally selected manifest');m=json.loads(raw)
    need(m['schema']=='late-frame-encoding-curation-manifest/1','known manifest')
    same(m['producing_revisions'],dict(encoding='e9d31bd71bee169a1f284737c9cbeb4ee886bce0',frame_tests='45c71e2fcc43be93f519218e77e8366bba3c733a'))
    names=[];total=0
    for row in m['records']:
        name=row['path'];path=PurePosixPath(name)
        need(not path.is_absolute()and str(path)==name and '..'not in path.parts and name not in names,'safe unique member')
        data,mode=read(root/name);same([len(data),mode,blob(data),hashlib.sha256(data).hexdigest()],[row[k]for k in ('bytes','mode','blob','sha256')]);names.append(name);total+=len(data)
    actual=[]
    for f in root.rglob('*'):
        need(not f.is_symlink(),'no symlink')
        if f.is_file():actual.append(f.relative_to(root).as_posix())
        else:need(f.is_dir(),'no special file')
    same(sorted(actual),sorted(names+['manifest.json']))
    receipt=json.loads((root/'encoding/receipt.json').read_bytes());need(receipt['status']=='passed-four-data-encodings','completed data encodings')
    same([receipt[k]for k in ('captured_members_executed','workers','queries','first_failure')],[0,0,0,None]);decoded=0
    for row in receipt['installations']:
        d=root/'encoding'/row['variant']/'installation';approval=json.loads((d/'approval.json').read_bytes());profile=json.loads((d/'profile.json').read_bytes())
        need(blob(json.dumps(profile,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode())==row['installation'],'profile identity')
        bundle=json.loads((d/'bundle.json').read_bytes());need(len(bundle['members'])==len(approval['members'])==43,'complete43')
        for source,pin in zip(bundle['members'],approval['members']):
            raw=base64.b64decode(source['source_b64'],validate=True);same([source['module'],len(raw),blob(raw)],[pin['module'],pin['bytes'],pin['blob']]);decoded+=1
    same(decoded,172)
    for mode,name in enumerate(('normal','optimized')):
        d=root/'frames'/name;report=json.loads((d/'report.json').read_bytes())
        same([report[k]for k in ('status','optimization','original_frames','cap_positives','first_failure')],['passed-independent-late-frame-data-controls',mode,16,16,None])
        same(report['API_calls'],dict(expected_request=38,expected_reply=38,receive=211));same(len(report['additive_refusals']),81);same(len(report['unknown_API_refusals']),18)
        same(report['guards'],dict(process=0,network=0,Source_import=0,foreign_execution=0,encoder=0,writes=0));same((d/'stderr.bin').read_bytes(),b'')
    print(json.dumps(dict(status='passed-saved-byte-and-data-inspection',members=len(names)+1,listed_bytes=total,
        approved_source_members_decoded=decoded,retained_code_executed=0,limits='Saved consistency, not producer replay, execution authentication or runtime/worker authority.'),indent=2))


if __name__=='__main__':
    def audit(event,args):
        if event.startswith('socket.')or event in ('subprocess.Popen','os.system','os.exec','os.posix_spawn','os.fork')or event=='import'and(args[0]=='surface'or args[0].startswith('surface.')):
            raise RuntimeError('saved data only')
    sys.addaudithook(audit);main()
