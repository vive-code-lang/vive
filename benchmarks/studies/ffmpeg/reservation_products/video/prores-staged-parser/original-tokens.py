"""Count the two exported private procedures with the frozen public tokenizers."""
from pathlib import Path
import json,os,sys
r=Path(__file__).resolve().parents[1];sys.path.append('/root/.pyenv/versions/3.12.13/lib/python3.12/site-packages')
os.environ['TIKTOKEN_USE_EXTERNAL_VOCAB']='1';os.environ['TIKTOKEN_CACHE_DIR']='/tmp/data-gym-cache'
import tiktoken
codecs={m:tiktoken.get_encoding(m)for m in ('o200k_base','cl100k_base')};result={}
for pkg,proc in [('prores','prores_frame_fields'),('vp9','vp9_frame_class')]:
    out={}
    for name,where in [('ordinary',r/'unstaged/project'),('staged',r/'project')]:
        text=(where/'ports/ffmpeg'/pkg/'parser/frame.vive').read_text();start=text.index('proc '+proc+' in ');end=text.index('\nend\n',start)+5;body=text[start:end]
        out[name]=dict(bytes=len(body.encode()),**{k:len(e.encode_ordinary(body))for k,e in codecs.items()})
    result[pkg]=out
(r/'providers/tokens.json').write_text(json.dumps(result,indent=2)+'\n');print(result)
