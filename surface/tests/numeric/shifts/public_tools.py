from pathlib import Path
import json,subprocess,sys,hashlib
R=Path.cwd();out=Path(sys.argv[1]);out.mkdir();source=R/'surface/tests/numeric/shifts/candidate.vive';python=str(R/'.venv/bin/python');rows=[]
def invoke(identity,args,code):
 p=subprocess.run([python,*map(str,args)],cwd=R,text=True,capture_output=True)
 (out/(identity+'.stdout')).write_text(p.stdout);(out/(identity+'.stderr')).write_text(p.stderr)
 if p.returncode!=code:raise ValueError((identity,p.returncode,p.stderr))
 d=json.loads(p.stdout);rows.append(dict(id=identity,returncode=p.returncode,actual=d));return d
# Separate Root tool route checks, frozen after Source b8e308f60 and before implementation.
for identity,entry,inputs,expected,code in [
 ('literal-zero-nonzero-min','keep',[2],{'status':'ok','value':2},0),
 ('large-result-exact-wire','left',[1,63],{'status':'ok','value':'9223372036854775808'},0),
 ('literal64-dynamic-zero-trap','literal_right',[0],{'status':'trap'},1),
 ('out-of-context-data-constant','constant_right',[63],{'status':'ok','value':1},0)]:
 actual=invoke(identity,['surface/vive','run',source,'--entry',entry,'--inputs',json.dumps(inputs)],code)
 if actual!=expected:raise ValueError((identity,actual,expected))
for entry,domains in [('keep',{'Positive':[2,17]}),('left',{'Word':[0,'18446744073709551615'],'Count':[0,'18446744073709551615']})]:
 api=invoke('api-'+entry,['surface/vive','api',source,'--entry',entry],0)
 if api['domains']!=domains:raise ValueError('unexpected API domain/default')
 schema={k:v for k,v in api.items() if k!='fingerprint'}
 if hashlib.sha256(json.dumps(schema,sort_keys=True,separators=(',',':')).encode()).hexdigest()!=api['fingerprint']:raise ValueError('fingerprint')
 context=invoke('context-'+entry,['surface/tools/context.py',source,'--entry',entry],0)
 if context['domains']!=domains:raise ValueError('unexpected context domain/default')
(out/'summary.json').write_text(json.dumps({'status':'passed separate Root CLI/context route','observations':rows,'limits':'Four CLI Reference observations and four API/context calls; original24math/sixhost corpus separate. No native build, editor or whole-agent cost gate.'},indent=2)+'\n')
print('4 actual CLI Reference +4 API/context calls pass; no public count-role/default leak')
