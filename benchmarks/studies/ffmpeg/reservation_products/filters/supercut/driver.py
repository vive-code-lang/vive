"""Run the original four-way whole-program and named-function band-filter profiles."""
from pathlib import Path
from reservation_products.filters import common
from reservation_products.filters.build import retrieve
from reservation_products.filters.marked_jobs import marked
from reservation_products.filters.registered import build

SYMBOLS = ('vive_supercut_band_pair','__wrap_vive_supercut_band_pair','vscut_coefficients_can_run',
           'get_coeffs_native','get_coeffs_checked','ff_vive_supercut_sin','ff_vive_supercut_square',
           'ff_vive_supercut_sqrt','vive_supercut_section_f32','vive_supercut_section_f64')


def pcm(path):
    data = path.read_bytes()
    assert len(data)==176400
    return data


def jobs(study,products,work):
    roles = ('stock','prior','selected','denied')
    result = []
    for origin in common.ORIGINS:
        for name,fmt in [('asuperpass','fltp'),('asuperstop','dblp')]:
            for count in (23,1024):
                key = f'{origin}-{name}-{fmt}-n{count}'
                if not common.requested(products,key):
                    continue
                media = products.inputs.get('chorusnoise-wav') or retrieve(
                    'https://fate-suite.ffmpeg.org/audio-reference/chorusnoise_2ch_44kHz_s16.wav',products.cache/'filter-sdk/chorusnoise.wav')
                graph = f'asetnsamples=n={count}:p=0,aformat=sample_fmts={fmt},{name}=centerf=1200:qfactor=1.4:order=12:level=0.625'
                options = ['-v','error','-nostdin','-threads','1','-filter_threads','1','-bitexact','-t','0.25','-i',media,
                           '-af',graph,'-c:a','pcm_f64le','-bitexact','-f','f64le','pipe:1']
                calls = {role:[study.exe(products,origin+'-'+role),*options] for role in roles}
                result.append(marked(key,calls,calls,pcm,11025,'stereo output sample frames','whole='+','.join(SYMBOLS)))
    return result
