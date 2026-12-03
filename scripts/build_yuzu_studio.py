"""Gallery for the approved Yuzu illustrations and Butter & Ink palette."""
import json
from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ASSETS = ROOT / 'assets/brand'


def render_yuzu_studio():
    concepts = json.loads((ASSETS / 'mascot/styles.json').read_text())
    palette = json.loads((ASSETS / 'theme.json').read_text())
    base = '../../assets/brand/'
    rows = []
    for concept in concepts:
        ident = concept['id']
        downloads = [f'<a href="{base}mascot/{ident}.png" download>Transparent PNG</a>',
                     f'<a href="{base}generated/motion/{ident}.svg" download>Moving SVG</a>']
        for scheme in ['light', 'dark']:
            for extension in ['gif', 'webm']:
                filename = f'{ident}-{scheme}.{extension}'
                if (ASSETS / 'generated/motion' / filename).exists():
                    downloads.append(f'<a href="{base}generated/motion/{filename}" download>{scheme.title()} {extension.upper()}</a>')
        stages = ''.join(f'''<figure class="yuzu-stage stage-{scheme}"><figcaption>{scheme.title()} / Yuzu</figcaption><img class="yuzu-dancer" src="{base}mascot/{ident}.png" alt="{escape(concept['alt'])}" width="{concept['width']}" height="{concept['height']}" loading="lazy"><span class="yuzu-wordmark" aria-hidden="true">vive</span></figure>''' for scheme in ['light', 'dark'])
        rows.append(f'''<article class="yuzu-direction" id="{ident}"><div class="direction-copy"><span class="direction-code">{escape(concept['style'])}</span><h2>{escape(concept['name'])}</h2><p>{escape(concept['reason'])}</p><p class="direction-use">{escape(concept['use'])}</p><div class="direction-downloads">{''.join(downloads)}</div></div><div class="direction-pair">{stages}</div></article>''')
    configurations = []
    for scheme in ['light', 'dark']:
        swatches = ''.join(f'<li><span style="background:{color}"></span><strong>{role.replace("_", " ").title()}</strong><code>{color}</code></li>' for role, color in palette[scheme].items())
        configurations.append(f'<article class="yuzu-config stage-{scheme}"><h3>{scheme.title()} configuration</h3><ul>{swatches}</ul></article>')
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Vive Yuzu studio</title><meta name="description" content="Preview and download Golden Swing, Jive Club and Soft Shuffle in the light and dark Butter &amp; Ink palette."><meta name="theme-color" content="{palette['light']['canvas']}"><link rel="icon" href="{base}icons/favicon.svg"><link rel="stylesheet" href="../../assets/site.css"><link rel="stylesheet" href="../../assets/yuzu-studio.css"><link rel="stylesheet" href="../../assets/interface.css"><script src="../../assets/interface.js" defer></script><script src="../../assets/yuzu-studio.js" defer></script></head>
<body><a class="skip" href="#main">Skip to artwork</a><header class="yuzu-header"><a class="yuzu-home" href="../../index.html" aria-label="Vive documentation home">vive<span>Yuzu studio</span></a><nav aria-label="Studio"><a href="#directions">Illustrations</a><a href="#colors">Light &amp; dark</a></nav><button id="yuzu-theme" type="button" aria-label="Switch to dark theme">Dark</button></header>
<main id="main"><section class="yuzu-hero"><div class="yuzu-hero-copy"><h1>Yuzu<br><em>studio</em></h1><p>Use Golden Swing for official Vive artwork. Choose Jive Club or Soft Shuffle for community covers and stickers.</p><div class="yuzu-actions"><a class="yuzu-button" href="#directions">Compare styles</a><a href="../../docs/surface/README.html">Explore the language</a></div></div><div class="yuzu-hero-art"><img src="{base}mascot/{concepts[0]['id']}.png" alt="{escape(concepts[0]['alt'])}" width="{concepts[0]['width']}" height="{concepts[0]['height']}"></div></section>
<section class="yuzu-directions" id="directions"><div class="yuzu-section-intro"><p>Preview on light and dark backgrounds</p><div class="motion-control"><button id="yuzu-motion" type="button" aria-pressed="false">Play the sway</button><span id="yuzu-motion-status" role="status">Motion paused</span></div></div>{''.join(rows)}<p class="yuzu-motion-note">The two-second previews move each illustration as a whole. Reduced motion pauses the preview and animated SVGs. To add GIF and WebM downloads to a local build, run <code>make mascot-motion</code> before rebuilding the site. <a href="../../docs/design-identity.html#regenerate">Set up the export tools</a>.</p></section>
<section class="yuzu-colors" id="colors"><div class="yuzu-section-heading"><h2>Butter &amp; Ink</h2><p>Use the role names below to match the colors in Vive’s interface. Download both themes as JSON or CSS.</p></div><div class="yuzu-config-pair">{''.join(configurations)}</div><div class="yuzu-actions"><a class="yuzu-button" href="{base}generated/themes-yuzu.json" download>Theme JSON</a><a href="{base}generated/themes.css" download>CSS variables</a><a href="{base}mascot/styles.json">Source art &amp; generation prompts</a></div></section>
<section class="yuzu-recommendation"><h2>Logos and covers</h2><p>The asset kit includes wordmarks, GitHub avatars and previews, README animations and matching posters.</p><a href="../index.html">Open the complete brand kit</a></section></main><footer class="yuzu-footer"><a href="../../index.html">Vive documentation</a><a href="../../docs/design-identity.html">Identity &amp; asset guide</a></footer></body></html>'''
