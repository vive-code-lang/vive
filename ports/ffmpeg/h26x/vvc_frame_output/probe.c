/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Appended to the pinned VVC decoder TU by check.py to call its static lifecycle. */
#include <stdio.h>
static int fail_at, prefix_mode, early_ref, available;
static VVCContext d;
static VVCFrameContext fc;
static SliceContext slice;
static VVCFrame ref;
static VVCSPS sps;
static VVCPPS pps;
static H266RawPictureHeader ph;
static H266RawSliceHeader sh;
static H2645SEIFilmGrainCharacteristics h274;
static AVFilmGrainParams grain;
static int service(int id) { printf(" %d",id); return id == fail_at ? -1000-id : 0; }

int probe_ff_vvc_sei_decode(VVCSEI *s, const H266RawSEI *raw, const VVCFrameContext *f)
{
    printf(" prefix%u",(unsigned)(uintptr_t)raw);
    return prefix_mode == 2 && (uintptr_t)raw == 2 ? AVERROR_INVALIDDATA : prefix_mode == 1;
}
int probe_ff_vvc_set_new_ref(VVCContext *s, VVCFrameContext *f, AVFrame **out)
{
    int ret=service(1);
    if (ret == 0 || early_ref) { f->ref = &ref; *out = ref.frame; }
    return ret;
}
int probe_ff_h2645_sei_to_frame(AVFrame *frame, H2645SEI *sei, enum AVCodecID codec, AVCodecContext *ctx,
                                 const H2645VUI *vui, unsigned y, unsigned uv, int seed)
{
    printf(" side(%d,%d,%u,%u,%d)",frame==ref.frame,codec==AV_CODEC_ID_VVC,y,uv,seed);
    return service(2);
}
const AVFilmGrainParams *probe_av_film_grain_params_select(const AVFrame *frame)
{
    printf(" select(%d)",frame==ref.frame);
    return available ? &grain : NULL;
}
int probe_ff_thread_get_buffer(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    printf(" buffer(%d,%d,%d,%d)",frame->width,frame->height,frame->format,flags);
    return service(3);
}
int probe_av_frame_copy_props(AVFrame *dst, const AVFrame *src) { return service(4); }
void probe_ff_vvc_bump_frame(VVCContext *s, VVCFrameContext *f) { service(5); }
int probe_ff_vvc_output_frame(VVCContext *s, VVCFrameContext *f, AVFrame *out, int prior, int flush)
{
    printf(" out(%d,%d,%d)",out->pts==AV_NOPTS_VALUE,prior,flush);
    return service(6);
}
int probe_ff_vvc_frame_rpl(VVCContext *s, VVCFrameContext *f, SliceContext *sc) { return service(7); }
int probe_ff_vvc_frame_thread_init(VVCFrameContext *f) { return service(8); }
void probe_ff_vvc_unref_frame(VVCFrameContext *f, VVCFrame *picture, int flags)
{
    printf(" drop(%d,%d)",picture==&ref,flags);
}
int probe_ff_h274_apply_film_grain(AVFrame *out, const AVFrame *in, const AVFilmGrainParams *fg)
{
    printf(" h274(%d)",out==ref.frame_grain && in==ref.frame && fg==&grain); return service(9);
}
int probe_ff_aom_apply_film_grain(AVFrame *out, const AVFrame *in, const AVFilmGrainParams *fg)
{
    printf(" aom(%d)",out==ref.frame_grain && in==ref.frame && fg==&grain); return service(10);
}
int probe_ff_h274_hash_init(H274HashContext **ctx, int type)
{
    printf(" digest(%d)",type); return service(11);
}
int probe_ff_h274_hash_verify(H274HashContext *ctx, const H274SEIPictureHash *digest,
                              const AVFrame *frame, int width, int height)
{
    printf(" verify(%d,%d,%d)",frame==ref.frame,width,height); return service(12);
}
static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    printf(" log%d[",level); vprintf(fmt,args); putchar(']');
}
static void begin_cases(void)
{
    CodedBitstreamUnit units[6] = {{0}};
    d.current_frame.units=units; d.current_frame.nb_units=6;
    for (int i=0;i<6;i++) {
        units[i].type=(i==0||i==2||i==4) ? VVC_PREFIX_SEI_NUT : VVC_SUFFIX_SEI_NUT;
        units[i].content_ref=(void *)(uintptr_t)i;
    }
    for (int pattern=0;pattern<96;pattern++) {
        static const unsigned types[] = {VVC_TRAIL_NUT,VVC_IDR_W_RADL,VVC_RADL_NUT,VVC_RASL_NUT};
        d.vcl_unit_type=types[pattern%4];
        d.temporal_id=(pattern/4)%2; ph.ph_non_ref_pic_flag=(pattern/7)%2;
        sh.sh_no_output_of_prior_pics_flag=(pattern/3)%2; prefix_mode=pattern%3;
        fc.sei.common.film_grain_characteristics=(pattern%6) ? &h274 : NULL;
        h274.present=(pattern%5)!=0; h274.model_id=pattern%7==0 ? 2 : 0;
        fc.sei.common.aom_film_grain.enable=pattern&1;
        d.avctx->hwaccel=(pattern%9==0)?(const AVHWAccel *)(uintptr_t)1:NULL;
        d.avctx->export_side_data=pattern%6==2 ? AV_CODEC_EXPORT_DATA_FILM_GRAIN:0;
        available=pattern%8!=0; early_ref=pattern&1;
        for (fail_at=0;fail_at<=8;fail_at++) {
            d.poc_tid0=-7; d.film_grain_warning_shown=pattern&1; ref.needs_fg=27;
            fc.ref=NULL; fc.output_frame->pts=43; ref.frame_grain->width=-1;
            printf("begin %d %d",pattern,fail_at);
            int status=frame_start(&d,&fc,&slice);
            printf(" result=%d ref=%d tid=%d grain=%d width=%d warned=%d\n",status,fc.ref!=NULL,
                   d.poc_tid0,ref.needs_fg,ref.frame_grain->width,d.film_grain_warning_shown);
        }
    }
}
static void end_cases(void)
{
    fc.ref=&ref;available=1;
    for (int pattern=0;pattern<96;pattern++) {
        ref.needs_fg=pattern&1; grain.type=(pattern/2)%3+1;
        d.avctx->hwaccel=(pattern&8)?(const AVHWAccel *)(uintptr_t)1:NULL;
        d.avctx->err_recognition=((pattern&16)?AV_EF_CRCCHECK:0)|((pattern&32)?AV_EF_EXPLODE:0);
        fc.sei.picture_hash.present=!(pattern%3);fc.sei.picture_hash.hash_type=(pattern/4)%3;
        for (int failure=0;failure<=4;failure++) {
            fail_at=failure?failure+8:0;
            printf("end %d %d",pattern,fail_at);
            int status=frame_end(&d,&fc);
            printf(" result=%d\n",status);
        }
    }
}
int main(void)
{
    av_log_set_level(AV_LOG_DEBUG);av_log_set_callback(capture);
    d.avctx=avcodec_alloc_context3(NULL);
    ref.frame=av_frame_alloc();ref.frame_grain=av_frame_alloc();fc.output_frame=av_frame_alloc();
    ref.frame->format=AV_PIX_FMT_YUV420P;ref.frame->width=33;ref.frame->height=25;ref.poc=-78;
    ref.frame_grain->buf[0]=av_buffer_alloc(1);
    sps.bit_depth=10;pps.width=31;pps.height=23;
    fc.ps.sps=&sps;fc.ps.pps=&pps;fc.ps.ph.r=&ph;fc.ps.ph.poc=93;fc.decode_order=21;slice.sh.r=&sh;
    begin_cases();
    end_cases();
    av_frame_free(&ref.frame_grain);av_frame_free(&ref.frame);av_frame_free(&fc.output_frame);
    d.avctx->hwaccel=NULL;avcodec_free_context(&d.avctx);
    return 0;
}
