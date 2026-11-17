/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Build once against each mxfenc.c. Output is the unmodified registered callback's
 * result, latched IO error, collected log events and complete AVIO payload. */
#include VIVE_MXF_DESCRIPTOR_SOURCE

static uint32_t warnings;
static void capture_log(void *ctx, int level, const char *fmt, va_list args)
{
    char message[256];
    vsnprintf(message, sizeof(message), fmt, args);
    if (strstr(message,"mastering display primaries")) warnings |= 1;
    if (strstr(message,"mastering display luminances")) warnings |= 2;
    if (strstr(message,"number of audio channels shall")) warnings |= 4;
    if (strstr(message,"d10_channelcount <")) warnings |= 8;
    if (strstr(message,"d10_channelcount shall")) warnings |= 16;
}

/* Exercise AVIO's write and seek failures independently of the nonseekable
 * public CLI checks, including errors while updating a set's stored length. */
typedef struct Output {
    uint8_t bytes[8192];
    unsigned pos, end, fail_after;
    int refuse_seek;
} Output;
static int write_packet(void *opaque, const uint8_t *src, int n)
{
    Output *o=opaque;
    if (o->pos+n > o->fail_after) return AVERROR(EIO);
    memcpy(o->bytes+o->pos,src,n);
    o->pos+=n; o->end=FFMAX(o->pos,o->end);
    return n;
}
static int64_t seek_packet(void *opaque, int64_t pos, int whence)
{
    Output *o=opaque;
    if (o->refuse_seek || whence!=SEEK_SET || pos<0 || pos>sizeof(o->bytes)) return AVERROR(ESPIPE);
    return o->pos=pos;
}
static void record(uint32_t value) { av_assert0(fwrite(&value,sizeof(value),1,stdout)==1); }
static unsigned rnd(unsigned *state, unsigned bound)
{
    unsigned x=*state;
    x^=x<<13; x^=x>>17; x^=x<<5; *state=x;
    return x%bound;
}

static void test(unsigned seed, int family, int io_mode)
{
    static const int heights[]={82,480,486,512,576,608,720,1080,1928};
    static const int pixels[]={AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV422P10LE,AV_PIX_FMT_YUV444P16LE,
                               AV_PIX_FMT_GRAY16LE,AV_PIX_FMT_GBRP12LE,AV_PIX_FMT_RGBA};
    static const int codecs[]={AV_CODEC_ID_DVVIDEO,AV_CODEC_ID_MPEG2VIDEO,AV_CODEC_ID_H264,AV_CODEC_ID_DNXHD,
                               AV_CODEC_ID_PRORES,AV_CODEC_ID_JPEG2000,AV_CODEC_ID_FFV1};
    static const enum MXFMetadataSetType subs[]={0,AVCSubDescriptor,JPEG2000SubDescriptor,FFV1SubDescriptor};
    static const UID *const keys[]={&mxf_cdci_descriptor_key,&mxf_rgba_descriptor_key,&mxf_mpegvideo_descriptor_key};
    static const enum ULIndex callbacks[]={INDEX_MPEG2,INDEX_WAV,INDEX_AES3,INDEX_D10_AUDIO,INDEX_S436M};
    static const AVRational rational[]={{1,2},{1,4},{2,3},{1,100000},{0,1},{1,1},{1000,1},{-3,2},
                                       {INT32_MAX,17},{-INT32_MAX,93},{17,29},{1001,24000}};
    static const UID codec={6,14,43,52,1,1,1,0,0,0,0,0,0,0,3,0};
    static unsigned char init[]={0x58,0xa1,0,0xe4,3};
    static const FFOutputFormat *const modes[]={&ff_mxf_muxer,&ff_mxf_d10_muxer,&ff_mxf_opatom_muxer};
    const FFOutputFormat *mode=modes[rnd(&seed,3)];
    int slot=callbacks[family];
    MXFContext m={0}; MXFStreamContext sc={0}; AVCodecParameters par={0};
    AVStream st={.index=(int)rnd(&seed,7),.codecpar=&par,.priv_data=&sc};
    AVFormatContext fmt={.priv_data=&m,.oformat=&mode->p};
    Output out={.fail_after=sizeof(out.bytes)};
    AVMasteringDisplayMetadata mastering={0};
    AVPacketSideData side={.type=AV_PKT_DATA_MASTERING_DISPLAY_METADATA,.data=(uint8_t *)&mastering,.size=sizeof(mastering)};
    uint8_t *buffer=NULL; unsigned n;
    par.codec_id=family==0?codecs[rnd(&seed,FF_ARRAY_ELEMS(codecs))]:family==4?AV_CODEC_ID_SMPTE_436M_ANC:
                 rnd(&seed,2)?AV_CODEC_ID_PCM_S24LE:AV_CODEC_ID_PCM_S16LE;
    par.width=147+rnd(&seed,2000); par.height=heights[rnd(&seed,FF_ARRAY_ELEMS(heights))];
    par.format=pixels[rnd(&seed,FF_ARRAY_ELEMS(pixels))];
    par.chroma_location=rnd(&seed,7); par.color_range=rnd(&seed,3); par.field_order=rnd(&seed,6);
    par.color_primaries=rnd(&seed,13); par.color_trc=rnd(&seed,19); par.color_space=rnd(&seed,15);
    par.profile=rnd(&seed,6); par.level=rnd(&seed,16);
    par.ch_layout.nb_channels=1+rnd(&seed,12); par.sample_rate=48000; par.block_align=par.ch_layout.nb_channels*3;
    sc.interlaced=rnd(&seed,2); sc.field_dominance=rnd(&seed,3); sc.cid=(int)rnd(&seed,4)+1268;
    sc.signal_standard=rnd(&seed,4); sc.picture_descriptor_key=keys[rnd(&seed,3)];
    sc.sub_descriptor=subs[rnd(&seed,4)]; sc.container_ul=&mxf_essence_container_uls[slot].container_ul; sc.codec_ul=&codec;
    sc.aspect_ratio=av_make_q(7+rnd(&seed,13),1+rnd(&seed,6)); sc.video_bit_rate=5000000+rnd(&seed,12000000);
    sc.low_delay=rnd(&seed,2); sc.seq_closed_gop=(int)rnd(&seed,3)-1; sc.max_gop=rnd(&seed,200);
    sc.b_picture_count=rnd(&seed,10); sc.micro_version=rnd(&seed,4);
    sc.j2k_info=(j2k_info_t){.j2k_rsiz=131,.j2k_x0siz=19,.j2k_y0siz=17,.j2k_xtsiz=128,.j2k_ytsiz=80,.j2k_xt0siz=3,.j2k_yt0siz=1,
                             .j2k_comp_desc={7,1,1,9,2,2,9,2,2,7,1,1}};
    if (rnd(&seed,2)) { par.extradata=init; par.extradata_size=sizeof(init); }
    if (rnd(&seed,5)) { par.coded_side_data=&side; par.nb_coded_side_data=1; }
    mastering.has_primaries=rnd(&seed,2); mastering.has_luminance=rnd(&seed,2);
    for(int i=0;i<10;++i) {
        AVRational q=rational[rnd(&seed,FF_ARRAY_ELEMS(rational))];
        if(i<6) mastering.display_primaries[i/2][i%2]=q;
        else if(i<8) mastering.white_point[i-6]=q;
        else if(i==8) mastering.max_luminance=q;
        else mastering.min_luminance=q;
    }
    m.time_base=av_make_q(1001,30000); m.edit_unit_byte_count=6; m.body_offset=1133;
    m.channel_count=rnd(&seed,3)?(int)rnd(&seed,9):-1; m.footer_partition_offset=rnd(&seed,2)?4096:0;
    if(io_mode) {
        int size=7+rnd(&seed,39);
        out.refuse_seek=io_mode&1;
        if (io_mode&2) out.fail_after=9+rnd(&seed,255);
        fmt.pb=avio_alloc_context(av_malloc(size),size,1,&out,NULL,write_packet,seek_packet);
        av_assert0(fmt.pb);
    } else av_assert0(avio_open_dyn_buf(&fmt.pb)==0);
    warnings=0;
    record(mxf_essence_container_uls[slot].write_desc(&fmt,&st));
    avio_flush(fmt.pb);
    record(fmt.pb->error); record(warnings);
    if (io_mode) {
        n=out.end; record(n); av_assert0(fwrite(out.bytes,1,n,stdout)==n);
        av_freep(&fmt.pb->buffer); avio_context_free(&fmt.pb);
    } else {
        n=avio_close_dyn_buf(fmt.pb,&buffer); record(n);
        av_assert0(fwrite(buffer,1,n,stdout)==n); av_free(buffer);
    }
}

int main(void)
{
    av_log_set_callback(capture_log);
    for (int family=0;family<5;family++)
        for(unsigned seed=1;seed<=(family==0?512:96);seed++)
            for(int io=0;io<4;io++) test(seed,family,io);
    return ferror(stdout)!=0;
}
