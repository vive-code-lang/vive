def replace(text,want,actual):
 assert text.count(want)==1,want
 return text.replace(want,actual)
def transform(unit,s):
 if unit=='pnm_parser':
  s=replace(s,'buf + buf_size - skip;', 'buf + buf_size;')
  key='        if (ret >= 0 && next + (uint64_t)ret <= INT_MAX)'
  return replace(s,key,'        if (pnmctx.type == 7 && avctx->pix_fmt == AV_PIX_FMT_MONOBLACK)\n            ret = avctx->width * avctx->height;\n'+key)
 if unit=='pnmdec':
  s=replace(s,'#include "put_bits.h"','#include "netpbm_native.h"\n#include "put_bits.h"')
  anchor='    int i, j, k, n, linesize, h, upgrade = 0, is_mono = 0;'
  s=replace(s,anchor,'''    if (!netpbm_native_packet(avpkt))
        return AVERROR_INVALIDDATA;
'''+anchor)
  key='    if (avctx->skip_frame >= AVDISCARD_ALL)'
  s=replace(s,key,'''    if (s->half && avctx->codec_id != AV_CODEC_ID_PHM)
        ff_init_half2float_tables(&s->h2f_tables);
'''+key)
  key='    avctx->bits_per_raw_sample = av_log2(s->maxval) + 1;'
  s=replace(s,key,'''    ret = netpbm_native_prepare(p, avpkt, (s->type < 4 && s->maxval < 256) ||
                                         (s->type == 7 && avctx->pix_fmt == AV_PIX_FMT_MONOBLACK));
    if (ret < 0) {
        avctx->bits_per_raw_sample = av_log2(s->maxval) + 1;
        av_frame_unref(p);
        return ret;
    }
'''+key)
  key='    *got_frame = 1;'
  return replace(s,key,'    if ((ret = netpbm_native_snapshot(p)) < 0)\n        return ret;\n'+key)
 raise KeyError(unit)
