"""Render the actual README for a local Chrome DevTools review."""
import re
from pathlib import Path
import markdown

ROOT=Path(__file__).resolve().parents[1]


def render_readme():
    content=markdown.markdown((ROOT/'README.md').read_text(),extensions=['fenced_code','tables'])
    def link(match):
        value=match[1]
        if value.startswith('docs/vive/'):value='docs/'+value[len('docs/vive/'):]
        if value.startswith('docs/') and value.endswith('.md'):value=value[:-3]+'.html'
        if value=='AGENTS.md':value='source/AGENTS.md'
        if value in ('surface/spec/SPEC.md','core/spec/SPEC.md'):
            value=value[:-3]+'.html'
        elif value.startswith('surface/') and value.endswith('.md'):
            value='docs/'+value[:-3]+'.html'
        elif value.startswith('core/'):
            value='https://github.com/vive-code-lang/vive/blob/main/'+value
        return 'href="'+value+'"'
    content=re.sub(r'href="([^"]+)"',link,content)
    return '''<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Vive README preview</title><style>
:root{color-scheme:light;--background:#ffffff;--foreground:#1f2328;--muted:#59636e;--border:#d1d9e0;--code:#f6f8fa;--link:#0969da}@media(prefers-color-scheme:dark){:root{color-scheme:dark;--background:#0d1117;--foreground:#e6edf3;--muted:#9198a1;--border:#3d444d;--code:#151b23;--link:#4493f8}}*{box-sizing:border-box}body{margin:0;background:var(--background);color:var(--foreground);font:16px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif}article{max-width:1012px;margin:32px auto;padding:32px;border:1px solid var(--border);border-radius:6px}h2{font-size:24px;line-height:1.25;margin:32px 0 16px;padding-bottom:8px;border-bottom:1px solid var(--border)}p{margin:16px 0}a{color:var(--link);text-decoration:none}a:hover{text-decoration:underline}a:focus-visible{outline:2px solid var(--link);outline-offset:4px}picture,img{display:block;max-width:100%}img{height:auto}p[align="center"]>img{margin-inline:auto}pre{background:var(--code);border-radius:6px;padding:16px;overflow:auto;font:85%/1.6 ui-monospace,SFMono-Regular,monospace}code{background:var(--code);padding:2px 5px;border-radius:4px;font:85% ui-monospace,SFMono-Regular,monospace}pre code{font-size:inherit;padding:0}li{margin:8px 0}@media(max-width:650px){article{border:0;border-radius:0;padding:20px 16px;margin:0}h2{font-size:22px}}
</style></head><body><article class="markdown-body">'''+content+'</article></body></html>'
