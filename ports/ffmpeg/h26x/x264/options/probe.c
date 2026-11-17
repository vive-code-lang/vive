/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Use the pinned declaration for private x264 parameters. The encoder opened
 * here is the one from the registry linked into this executable. */
#define ff_libx264_encoder probe_libx264_encoder
#define ff_libx264rgb_encoder probe_libx264rgb_encoder
#define ff_libx262_encoder probe_libx262_encoder
#include XCO_PINNED_WRAPPER
#undef ff_libx264_encoder
#undef ff_libx264rgb_encoder
#undef ff_libx262_encoder

static uint32_t bits_of_float(float f)
{
    uint32_t u;
    memcpy(&u, &f, sizeof(u));
    return u;
}

static void add_metadata(AVCodecContext *c, int i)
{
    if (i & 1) {
        AVFrameSideData *sd = av_frame_side_data_new(&c->decoded_side_data,&c->nb_decoded_side_data,
                                  AV_FRAME_DATA_CONTENT_LIGHT_LEVEL,sizeof(AVContentLightMetadata),0);
        av_assert0(sd);
        AVContentLightMetadata *l = (AVContentLightMetadata *)sd->data;
        l->MaxCLL = 800+i; l->MaxFALL = 200+2*i;
    }
    if (i & 2) {
        AVFrameSideData *sd = av_frame_side_data_new(&c->decoded_side_data,&c->nb_decoded_side_data,
                                  AV_FRAME_DATA_MASTERING_DISPLAY_METADATA,sizeof(AVMasteringDisplayMetadata),0);
        av_assert0(sd);
        AVMasteringDisplayMetadata *m = (AVMasteringDisplayMetadata *)sd->data;
        m->has_primaries = !!(i&4); m->has_luminance = !!(i&8);
        for (int p = 0; p < 3; p++) for (int axis = 0; axis < 2; axis++)
            m->display_primaries[p][axis] = (AVRational){19 + 17*p + 3*axis, 99 + i};
        m->white_point[0] = (AVRational){3127,10000};
        m->white_point[1] = (AVRational){3290,10000};
        m->max_luminance = (i & 32) ? (AVRational){300000+i, 1} : (AVRational){1100+i,3};
        m->min_luminance = (AVRational){1+i,10007};
    }
}

static void observe(AVCodecContext *avctx, int i)
{
    X264Context *x4 = avctx->priv_data;
    printf("case %d",i);
#define XCO_INTEGER(name, source, dest) printf(" " #name "=%"PRId64, (int64_t)(dest));
#define XCO_FLOAT(name, source, dest) printf(" " #name "=%"PRIx32, bits_of_float(dest));
#include "fields.inc"
#undef XCO_INTEGER
#undef XCO_FLOAT
    printf(" rc=%d,%"PRIx32",%d,%d,%d,%d fps=%u/%u sar=%d/%d flags=%d,%d,%d,%d timing=%d,%d",
        x4->params.rc.i_rc_method, bits_of_float(x4->params.rc.f_vbv_buffer_init), x4->params.rc.i_bitrate,
        x4->params.rc.i_vbv_buffer_size, x4->params.rc.i_vbv_max_bitrate, x4->params.rc.b_stat_write,
        x4->params.i_fps_num, x4->params.i_fps_den, x4->params.vui.i_sar_width, x4->params.vui.i_sar_height,
        x4->params.b_open_gop, x4->params.b_repeat_headers, x4->params.b_full_recon, x4->params.b_sliced_threads,
        avctx->has_b_frames,x4->nb_reordered_opaque);
    printf(" color=%d,%d,%d,%d,%d",x4->params.vui.b_fullrange,x4->params.vui.i_colorprim,
           x4->params.vui.i_transfer,x4->params.vui.i_colmatrix,x4->params.vui.i_chroma_loc);
#if CONFIG_LIBX264_HDR10
    printf(" cll=%d,%d,%d",x4->params.content_light_level.b_cll,x4->params.content_light_level.i_max_cll,
           x4->params.content_light_level.i_max_fall);
    printf(" mastering=%d,%d,%d,%d,%d,%d,%d,%d,%d,%"PRId64",%"PRId64,
           x4->params.mastering_display.b_mastering_display,
           x4->params.mastering_display.i_red_x,x4->params.mastering_display.i_red_y,
           x4->params.mastering_display.i_green_x,x4->params.mastering_display.i_green_y,
           x4->params.mastering_display.i_blue_x,x4->params.mastering_display.i_blue_y,
           x4->params.mastering_display.i_white_x,x4->params.mastering_display.i_white_y,
           x4->params.mastering_display.i_display_max,x4->params.mastering_display.i_display_min);
#endif
    const AVPacketSideData *cpb=av_packet_side_data_get(avctx->coded_side_data,avctx->nb_coded_side_data,
                                                       AV_PKT_DATA_CPB_PROPERTIES);
    av_assert0(cpb);
    const AVCPBProperties *p=(const AVCPBProperties *)cpb->data;
    printf(" cpb=%"PRId64",%"PRId64",%"PRId64" header=",p->buffer_size,p->max_bitrate,p->avg_bitrate);
    for (int n=0;n<avctx->extradata_size;n++) printf("%02x",avctx->extradata[n]);
    putchar('\n');
}

int main(void)
{
    static const enum AVPixelFormat formats[] = {AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV422P,
                                                 AV_PIX_FMT_YUV444P,AV_PIX_FMT_YUV420P10,AV_PIX_FMT_YUVJ420P};
    const AVCodec *codec = avcodec_find_encoder_by_name("libx264");
    if (!codec) return 1;
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 0; i < 96; i++) {
        AVCodecContext *c = avcodec_alloc_context3(codec);
        av_assert0(c);
        c->width=96; c->height=64; c->thread_count=1;
        c->time_base=(AVRational){1,30}; c->framerate=i&8?(AVRational){24,1}:(AVRational){0,1};
        c->sample_aspect_ratio=(AVRational){i+137,97+i};
        c->pix_fmt=formats[i%FF_ARRAY_ELEMS(formats)];
        c->i_quant_factor=0.62f+i/37.0f; c->b_quant_factor=1.0f+i/91.0f;
        c->bit_rate=i&1?149700:0; c->rc_buffer_size=i&1?131337:0;
        c->rc_max_rate=i&1?183212:0; c->rc_initial_buffer_occupancy=i&1?47163+i:0;
        c->qmin=i%3==0?2:-1; c->qmax=i%7==0?42:-1; c->max_qdiff=i%5+2;
        c->qcompress=i%5/5.0f; c->qblur=i%4/4.0f;
        c->flags |= i&4?AV_CODEC_FLAG_GLOBAL_HEADER:0;
        c->flags |= i&32?AV_CODEC_FLAG_CLOSED_GOP:0;
        c->thread_type=i&8?FF_THREAD_SLICE:FF_THREAD_FRAME;
        c->colorspace=i&2?AVCOL_SPC_BT709:AVCOL_SPC_UNSPECIFIED;
        c->color_range=i&16?AVCOL_RANGE_JPEG:AVCOL_RANGE_UNSPECIFIED;
        c->color_trc=i&4?AVCOL_TRC_SMPTE2084:AVCOL_TRC_UNSPECIFIED;
        c->color_primaries=i&8?AVCOL_PRI_BT2020:AVCOL_PRI_UNSPECIFIED;
        c->chroma_sample_location=i&32?AVCHROMA_LOC_LEFT:AVCHROMA_LOC_UNSPECIFIED;
        c->max_b_frames=i%3; c->gop_size=8+i%19; c->refs=i%2?-1:2;
        c->level=i%3==0?31:AV_LEVEL_UNKNOWN;
        av_opt_set(c->priv_data,"preset",i%3==0?"veryfast":"fast",0);
        if(i&1) av_opt_set(c->priv_data,"x264-params","aud=1:ref=2",0);
        if(i&2) av_opt_set(c->priv_data,"x264opts","subme=2:me=hex",0);
        if(i&4) av_opt_set_double(c->priv_data,"crf",17.0+i/10.0,0);
        if(i&16) av_opt_set_double(c->priv_data,"crf_max",34.25,0);
        add_metadata(c,i);
        int rc=avcodec_open2(c,codec,NULL);
        if(rc<0) { fprintf(stderr,"open %d returned %d\n",i,rc);return 1; }
        observe(c,i);
        avcodec_free_context(&c);
    }
    return 0;
}
