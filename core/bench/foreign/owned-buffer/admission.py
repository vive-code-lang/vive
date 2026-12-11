"""Misuse checks run against the same provider and module grant as the POSIX replay."""
from pathlib import Path
import json

def check(core,work,source,run):
    native=core/'.lake/build/bin/nativeC'
    vive=core/'.lake/build/bin/vive'
    body=source.read_text()
    rejected=[]
    def refuse(label,args,reason):
        result=run(args,status=1)
        assert not result.stdout and reason in result.stderr,(label,reason,result.stderr)
        rejected.append((label,result.stderr.strip()))
    refuse('ungranted',[native,'export',source,'probe','vive_ungranted'],'requires host trust')
    refuse('wrong-origin',[native,'export',source,'probe','vive_wrong','--trust-foreign-module',
                           core/'examples/resource/cursor.vive'],'requires host trust')
    variants=[
        ('reuse-input','started:\n','started:\n  buffer.len tmp data\n',"'data' is not definitely live"),
        ('read-refused-output','  call raw_target h data bytes io_error else wrong\n  pack job p h',
         '  call raw_target h data bytes io_error -> received bad_read\nbad_read:\n  buffer.len recv data\n  jump wrong\nreceived:\n  pack job p h',"'data' is not definitely live"),
        ('hold-buffer','ok gen handle err data gen','ok data gen handle err data gen','transfer on success'),
        ('output-on-err','ok handle data bytes io_error err handle','ok handle data bytes io_error err handle data','transfer on success')]
    for label,old,new,reason in variants:
        assert body.count(old)==1
        path=work/(label+'.vive');path.write_text(body.replace(old,new))
        refuse(label,[vive,'check',path],reason)
    for ty,reason in [('slice<word>','foreign object loans require noescape'),
                      ('bytes','foreign byte views require noescape'),
                      ('buffer<buffer<word>>','words or owned word buffers')]:
        path=work/('bad-type-'+str(len(rejected))+'.vive')
        path.write_text('private foreign trusted nounwind proc raw c vive_bad in x:'+ty+' ok = err =\n')
        refuse(ty,[vive,'check',path],reason)
    cross="""
proc crossed in a:slice<word> b:slice<word> q:Pending<Submitted>@a event:Receipt<Target>@b data?:buffer<word> n?:word er?:word done?:Settled@a ok a b data n er done err a b q
  call target_alone a q event data n er done else no
  return ok
no:
  return err
end
"""
    good=work/'same-route.vive';good.write_text(body+cross.replace('event:Receipt<Target>@b','event:Receipt<Target>@a'))
    run([vive,'check',good])
    bad=work/'other-route.vive';bad.write_text(body+cross)
    refuse('other-route',[vive,'check',bad],'scoped record belongs to a different view')
    source_word=work/'word-provider.vive'
    source_word.write_text('''private foreign trusted nounwind proc other c vive_provider_publish in x:word gen:word handle?:word ok gen handle err x gen
proc choose in x:word gen:word result?:word ok gen result err x gen
  call other x gen result ?
  return ok
end
''')
    run([native,'export',source_word,'choose','vive_word','--trust-foreign-module',source_word])
    refuse('cross-group-shape',[native,'export-local',source,'probe','vive_read',
            '--trust-foreign-module',source,'--from',source_word,'choose','vive_word',
            '--trust-foreign-module',source_word],'incompatible declarations across exports')
    (work/'negative.json').write_text(json.dumps(rejected,indent=2)+'\n')
    print(len(rejected),'checker/grant/ABI refusals at intended sites')
