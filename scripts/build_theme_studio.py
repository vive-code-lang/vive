"""Preferred Clover/Yuzu configurations and real mascot motion compositions."""
import json
from pathlib import Path
from html import escape

ROOT=Path(__file__).resolve().parents[1]
ASSETS=ROOT/'assets/mascots'


def render_theme_studio():
    themes=json.loads((ASSETS/'themes.json').read_text())
    variants=json.loads((ASSETS/'round-02/concepts.json').read_text())
    originals=json.loads((ASSETS/'round-01/concepts.json').read_text())
    base='../../assets/mascots/'
    palette_panels=[]
    for key,palette in themes['palettes'].items():
        modes=[]
        for scheme in ['light','dark']:
            roles=palette[scheme]
            style=';'.join('--role-'+role.replace('_','-')+':'+value for role,value in roles.items())
            tokens=''.join(f'<li><span style="background:{roles[role]}"></span><strong>{role.title()}</strong><code>{roles[role]}</code></li>' for role in ['canvas','surface','text','muted','accent','primary'])
            image='15-nori-orchard' if key=='clover' else '17-yuzu-swing'
            modes.append(f'<article class="mode-preview" style="{style}" data-scheme="{scheme}"><div class="mode-heading"><span>{scheme.title()}</span><span>{palette["name"]}</span></div><div class="mode-lockup"><img src="{base}round-02/originals/{image}.png" alt="{palette["name"]} mascot on a {scheme} surface" width="1280" height="1280"><strong>vive</strong></div><p>Small language.<br>Room for big ideas.</p><button class="sample-action" type="button" data-preview-config="{key}" data-preview-scheme="{scheme}">Preview {scheme} colors</button><ul class="role-list">{tokens}</ul></article>')
        palette_panels.append(f'<section class="palette-block" id="palette-{key}"><div class="palette-heading"><h3>{palette["name"]}</h3><button type="button" data-palette="{key}" aria-pressed="false">Try this palette</button></div><div class="scheme-pair">{"".join(modes)}</div><div class="palette-downloads"><button type="button" data-copy-palette="{key}">Copy light + dark JSON</button><a href="{base}generated/themes-{key}.json" download>JSON</a><a href="{base}generated/themes.css" download>CSS variables</a></div></section>')
    rows=[]
    for c in variants:
        key='yuzu' if c['id'].startswith(('16','17')) else 'clover'
        stages=[]
        downloads=[f'<a href="{base}generated/motion/{c["id"]}.svg" download>Transparent animated SVG</a>',f'<a href="{base}round-02/originals/{c["id"]}.png" download>Original PNG</a>']
        for scheme in ['light','dark']:
            roles=themes['palettes'][key][scheme]
            stages.append(f'<figure class="motion-stage" style="--stage:{roles["canvas"]};--stage-ink:{roles["text"]}"><figcaption>{scheme.title()} / {themes["palettes"][key]["name"]}</figcaption><img class="character-motion" src="{base}round-02/originals/{c["id"]}.png" alt="{c["name"]} with a gentle step and sway on a {scheme} surface" width="1280" height="1280" loading="lazy"><span class="motion-wordmark">vive</span></figure>')
            for extension,label in [('gif','GIF'),('webm','WebM'),('-poster.png','static poster')]:
                filename=f'{c["id"]}-{scheme}'+(extension if extension.startswith('-') else '.'+extension)
                if (ASSETS/'generated/motion'/filename).exists():downloads.append(f'<a href="{base}generated/motion/{filename}" download>{scheme.title()} {label}</a>')
        rows.append(f'<article class="motion-row"><div class="motion-caption"><span class="variant-number">{c["number"]:02} / round 02</span><h3>{escape(c["name"])}</h3><p>{escape(c["reason"])}</p><div class="motion-downloads">{"".join(downloads)}</div></div>{"".join(stages)}</article>')
    catalog=[]
    for c in originals+variants:
        catalog.append(f'<li><span>{c["number"]:02} / {escape(c["name"])}</span><a href="{base}generated/motion/{c["id"]}.svg" download>Animated SVG</a></li>')
    data=json.dumps(themes).replace('</','<\\/')
    return f'''<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Vive / Clover, Yuzu and a little motion</title><meta name="description" content="Vive's Clover and Yuzu theme configurations, four new mascot variations, light/dark previews and downloadable moving assets."><link rel="icon" href="{base}round-02/originals/17-yuzu-swing.png"><link rel="stylesheet" href="../../assets/mascots.css"><link rel="stylesheet" href="../../assets/mascot-themes.css"><script src="../../assets/mascot-themes.js" defer></script></head><body data-motion="off"><a class="studio-skip" href="#main">Skip to themes</a><header class="studio-header"><a class="studio-brand" href="index.html"><span class="vive-type">vive</span><span>Color &amp; motion studio</span></a><nav aria-label="Studio"><a href="#configurations">Theme configurations</a><a href="#motion">Moving mascots</a><a href="index.html">All 14 originals</a></nav><button id="studio-theme" type="button">Dark</button></header><main id="main"><section class="theme-hero"><div><p class="studio-label">Your favorites, a little further.</p><h1>Orchard light.<br>Citrus nights.</h1><p>The softness of Clover. The warmth of Yuzu. Four new ways to bring Nori, Yuzu and the dancing cherries into Vive's world.</p><div class="hero-actions"><a class="studio-button" href="#configurations">See both theme configurations</a><a class="quiet-link" href="#motion">Meet the moving cast</a></div><p class="hero-note">A preferred direction, still open for your final choice.</p></div><div class="theme-hero-art" aria-hidden="true"><img class="hero-nori character-motion" src="{base}round-02/originals/15-nori-orchard.png" alt="" width="1280" height="1280"><img class="hero-yuzu character-motion" src="{base}round-02/originals/17-yuzu-swing.png" alt="" width="1280" height="1280"><span>vive</span></div></section><section class="configurations" id="configurations"><div class="section-intro"><div><h2>Day and night.<br>Every color has a role.</h2></div><p>Both modes are shown together. Try a palette on the page, copy its full configuration, or download the JSON and CSS variables.</p></div>{"".join(palette_panels)}<p id="theme-copy-status" role="status" aria-live="polite"></p></section><section class="moving-section" id="motion"><div class="section-intro"><div><h2>A little step.<br>A little swing.</h2></div><p>New character art in your preferred colors, with gentle whole-character motion. Play or pause the preview; SVG exports also respect reduced-motion preferences.</p></div><div class="motion-toolbar"><button id="motion-toggle" type="button" aria-pressed="false">Play animation</button><a href="{base}generated/motion-manifest.json">Animation formats &amp; inventory</a></div>{"".join(rows)}<p class="motion-note">These are moving compositions around the illustrated poses, not an articulated character rig. GIF and WebM files are opt-in downloads; static posters are included.</p></section><section class="all-motion"><div class="section-intro"><div><h2>The whole cast<br>can find its groove.</h2></div><p>Self-contained transparent animated SVGs for all 18 directions. Keep exploring without losing your original shortlist.</p></div><ul class="animation-catalog">{"".join(catalog)}</ul></section><section class="theme-handoff"><h2>Keep the color.<br>Find the character.</h2><p>Mix a mascot with either palette, or keep refining the favorites. Final assets and the GitHub README will be locked after your explicit choice.</p><div class="hero-actions"><a class="studio-button" href="{base}vive-mascot-studio.zip" download>Download the art, themes &amp; motion</a><a class="quiet-link" href="index.html">Compare the original 14</a><a class="quiet-link" href="../../docs/18-domain-frontend.html">See Vive development progress</a></div></section></main><footer class="studio-footer"><span>Vive / from jive, with character</span><a href="../../index.html">Back to the research</a><span>Light/dark roles. Local assets. Motion you control.</span></footer><script id="theme-data" type="application/json">{data}</script></body></html>'''
