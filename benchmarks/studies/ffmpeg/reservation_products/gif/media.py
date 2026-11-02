"""Prepare the original FATE images, generated movies and LZW row inputs outside the clocks."""
from concurrent.futures import ThreadPoolExecutor
import ctypes
import json
from pathlib import Path
import random
import shutil
import struct
import subprocess
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
FATE = {
    'gif': ['Newtons_cradle_animation_book_2.gif', 'banner2.gif', 'deal.gif', 'm4nb.gif', 'tc217.gif'],
    'tiff': ['lzw_rgbaf32le.tif', 'lzw_rgbf32le.tif'],
}
GENERATED = [
    ('canvas-gray', 'gray', 127, 95, 6), ('screen-rgb', 'rgb8', 191, 96, 4),
    ('square-gray', 'gray', 256, 256, 1), ('ramp-rgb', 'rgb24', 111, 129, 1),
]
PALETTES = ('solid-aba', 'sparse-aba', 'unused-aba', 'stable', 'animated')


def gray_movie(path):
    if not path.exists():
        with path.open('wb') as stream:
            for frame in range(12):
                for y in range(360):
                    stream.write(bytes((x*9+y*5+(frame*27+x//17 if y%29 < 12 else 0)) & 255
                                       for x in range(640)))


def palette_movies(out):
    width, height = 320, 180
    palette = [0xff001021+(index << 8) for index in range(256)]
    changed = palette.copy()
    changed[1] = 0xff2255ee
    tables = [b''.join(struct.pack('<I', color) for color in values) for values in (palette, changed)]
    sparse = bytes(1 if (x*13+y)%29 == 0 else 2 for y in range(height) for x in range(width))
    for name in PALETTES:
        if (out/(name+'.bgra')).exists():
            continue
        with (out/(name+'.pal8')).open('wb') as raw, (out/(name+'.bgra')).open('wb') as expected:
            for frame in range(12):
                table = tables[name != 'stable' and frame%3 == 1]
                indices = sparse
                if name in ('solid-aba', 'unused-aba'):
                    indices = bytes([1 if name == 'solid-aba' else 2])*(width*height)
                elif name == 'animated':
                    indices = bytes(i+frame%5 if i > 1 else i for i in sparse)
                raw.write(indices+table)
                colors = [table[i:i+4] for i in range(0, 1024, 4)]
                expected.write(b''.join(colors[i] for i in indices))


def standalone_movie(out):
    path = out/'standalone.pal8'
    table = b''.join(struct.pack('<I', 0 if i == 0 else 0xff000000 | (i*0x73517)%0x1000000)
                     for i in range(256))
    with path.open('wb') as stream:
        for t in range(12):
            stream.write(bytes(0 if (x//11+y//7+t)%7 == 0 else 1+(x*3+y*5+t*17)%127
                               for y in range(180) for x in range(320)))
            stream.write(table)


def generated_source(name, width, height, frames):
    body = bytearray()
    rng = random.Random(9441)
    for t in range(frames):
        for y in range(height):
            if name == 'ramp-rgb':
                for x in range(width):
                    body.extend(((x*3+y)&255, (y*11+t)&255, (x^y)&255))
            elif name == 'square-gray':
                body.extend(rng.randbytes(width))
            elif name == 'canvas-gray':
                body.extend((x*9+y*3+(t*31 if (x+t)%30 < 10 else 0))&255 for x in range(width))
            else:
                body.extend((x^y^(t*31 if y%12 < 4 else 0))&255 for x in range(width))
    return body


def encode_lzw(fmt, source, pixel, width, height, frames):
    target = ('rgb8' if pixel == 'rgb24' else pixel) if fmt == 'gif' else ('rgb24' if pixel == 'rgb8' else pixel)
    return ['-nostdin', '-v', 'error', '-fflags', '+bitexact', '-f', 'rawvideo', '-pixel_format', pixel,
            '-s', f'{width}x{height}', '-r', '15', '-i', source, '-frames:v', str(frames),
            '-threads:v', '1', '-map', '0:v:0', '-c:v', fmt, '-flags:v', '+bitexact', '-pix_fmt', target,
            *(['-compression_algo', 'lzw'] if fmt == 'tiff' else []),
            '-f', 'gif' if fmt == 'gif' else 'image2pipe', 'pipe:1']


def gif_images(data):
    at = 13
    if data[10]&128:
        at += 3*(2 << (data[10]&7))
    while at < len(data):
        tag = data[at]
        at += 1
        if tag == 0x3b:
            return
        if tag == 0x21:
            at += 1
            while data[at]:
                at += 1+data[at]
            at += 1
            continue
        if tag != 0x2c:
            raise ValueError(f'Unexpected GIF image tag {tag:#x}')
        _, _, width, height, flags = struct.unpack_from('<HHHHB', data, at)
        at += 9
        if flags&128:
            at += 3*(2 << (flags&7))
        minimum, start = data[at], at+1
        at = start
        while data[at]:
            at += 1+data[at]
        at += 1
        yield 0, minimum, width, height, data[start:at]


def tiff_strips(data):
    endian = '<' if data[:2] == b'II' else '>'
    u16 = lambda at: struct.unpack_from(endian+'H', data, at)[0]
    u32 = lambda at: struct.unpack_from(endian+'I', data, at)[0]
    directory = u32(4)
    tags = {}
    for i in range(u16(directory)):
        p = directory+2+i*12
        tag, kind, count = struct.unpack_from(endian+'HHI', data, p)
        if tag in (256, 257, 258, 259, 273, 278, 279, 284):
            size, code = {1: (1, 'B'), 3: (2, 'H'), 4: (4, 'I')}[kind]
            start = p+8 if size*count <= 4 else u32(p+8)
            tags[tag] = struct.unpack_from(endian+str(count)+code, data, start)
    width, height = tags[256][0], tags[257][0]
    rows = tags.get(278, (height,))[0]
    bits, planar = tags.get(258, (1,)), tags.get(284, (1,))[0]
    strips = (height+rows-1)//rows
    for i, (offset, size) in enumerate(zip(tags[273], tags[279])):
        bpp = bits[i//strips] if planar == 2 else sum(bits)
        yield 1, 8, (width*bpp+7)//8, min(rows, height-(i%strips)*rows), data[offset:offset+size]


def decoded_rows(codec, records):
    state = ctypes.c_void_p()
    codec.ff_lzw_decode_open(ctypes.byref(state))
    try:
        for mode, bits, width, height, compressed in records:
            source = ctypes.create_string_buffer(compressed, len(compressed)+64)
            if codec.ff_lzw_decode_init(state, bits, source, len(compressed), mode):
                raise ValueError('FFmpeg refused an original LZW image')
            out = ctypes.create_string_buffer(width*height)
            for y in range(height):
                if codec.ff_lzw_decode(state, ctypes.byref(out, y*width), width) != width:
                    raise ValueError('FFmpeg produced an incomplete LZW row')
            yield mode, bits, width, height, compressed, out.raw
    finally:
        codec.ff_lzw_decode_close(ctypes.byref(state))


def write_card(path, rows):
    with path.open('wb') as out:
        out.write(struct.pack('<I', len(rows)))
        for mode, bits, width, height, compressed, pixels in rows:
            out.write(struct.pack('<IIIII', mode, bits, width, height, len(compressed)))
            out.write(compressed)
            out.write(pixels)
    return {'records': len(rows), 'pixels': sum(row[2]*row[3] for row in rows)}


def lzw_cards(media, stock):
    codec = ctypes.CDLL(str(stock/'codec.so'))
    summary = {}
    for fmt in ('gif', 'tiff'):
        generated = []
        for name, pixel, width, height, frames in GENERATED:
            path = media/(name+'.'+fmt)
            if not path.exists():
                data = generated_source(name, width, height, frames)
                cmd = encode_lzw(fmt, 'pipe:0', pixel, width, height, frames if fmt == 'gif' else 1)
                path.write_bytes(subprocess.check_output([stock/'ffmpeg', *cmd], input=data))
            generated.append(path)
        for cohort, paths in [('originals', [media/name for name in FATE[fmt]]), ('generated', generated)]:
            rows, bounded = [], []
            for path in paths:
                records = (gif_images if fmt == 'gif' else tiff_strips)(path.read_bytes())
                image = list(decoded_rows(codec, records))
                rows.extend(image)
                bounded.extend([image[0], image[-1]] if len(image) > 1 else image)
            name = fmt+'-'+cohort
            summary[name] = write_card(media/(name+'.bin'), bounded)
            summary[name+'-full'] = write_card(media/(name+'-full.bin'), rows)
    (media/'cards.json').write_text(json.dumps(summary, indent=2)+'\n')


def packet_card(probe, gif, output):
    result = subprocess.check_output([probe, '-v', 'error', '-f', 'gif', '-ignore_loop', '1', '-show_packets',
                                      '-show_entries', 'packet=pos,size', '-of', 'json', gif])
    data = gif.read_bytes()
    packets = json.loads(result)['packets']
    with output.open('wb') as card:
        card.write(b'GIFP'+struct.pack('<I', len(packets)))
        for packet in packets:
            pos, size = int(packet['pos']), int(packet['size'])
            card.write(struct.pack('<I', size)+data[pos:pos+size])


def prepare(study, args):
    out = study.output(args.cache)
    media = out/'media'
    media.mkdir(exist_ok=True)
    if study.id == 'gif-palette':
        palette_movies(media)
        return
    if study.id == 'gif-alpha':
        standalone_movie(media)
        return
    dictionary = study.id in ('gif-lzw', 'gif-unification')
    formats = ('gif', 'tiff') if dictionary else ('gif',)

    def original(item):
        fmt, name = item
        target = media/name
        if target.exists():
            return
        if 'fate' in args.inputs:
            shutil.copy2(args.inputs['fate']/fmt/name, target)
        else:
            with urlopen(f'https://fate-suite.ffmpeg.org/{fmt}/{name}') as source, target.open('wb') as dest:
                shutil.copyfileobj(source, dest)

    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(original, [(fmt, name) for fmt in formats for name in FATE[fmt]]))
    if study.id == 'gif-demux':
        normal = (HERE/'demux/normal.gif').read_bytes()
        for suffix, small, large in [('', 512, 32), ('-full', 65536, 2048)]:
            for name, block in [('short-blocks', b'\x01Z'*small), ('full-blocks', (b'\xff'+bytes(range(255)))*large)]:
                (media/(name+suffix+'.gif')).write_bytes(normal[:19]+b'\x21\xdf'+block+b'\0'+normal[19:])
            (media/('resync'+suffix+'.gif')).write_bytes(b'GIG8GiGFGiG\0'*(24576 if suffix else 128)+normal)
        return
    if study.id in ('gif-parser', 'gif-mux'):
        return
    gray_movie(media/'movie.raw')
    if dictionary:
        stock = out/('stock/lzw' if study.id == 'gif-unification' else 'stock')
        if (stock/'codec.so').is_file():
            lzw_cards(media, stock)
    if study.id != 'gif-lzw' and (out/'stock/ffprobe').is_file():
        shutil.copy2(HERE/'lifecycle/composited.packets', media/'composited.packets')
        for name in FATE['gif']:
            packet_card(out/'stock/ffprobe', media/name, media/(Path(name).stem+'.packets'))
