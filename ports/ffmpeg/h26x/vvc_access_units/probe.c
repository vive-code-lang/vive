/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Trace coded fragments through FFmpeg's VVC slice entry and injected services. */
#include <stdio.h>
static VVCContext d;
static VVCFrameContext f;
static CodedBitstreamContext cbs;
static CodedBitstreamH266Context raw;
static AVCodecContext av;
static AVPacket pkt;
static VVCSPS sps;
static VVCPPS pps;
static H266RawPPS raw_pps;
static H266RawSliceHeader sh;
static VVCFrame reference;
static SliceContext slices[4], *sp[4];
static CodedBitstreamUnit units[8];
static H2645NAL nals[8];
static uint8_t nal_bytes[8];
static int failure, count;
static int event(int n) { printf(" %d",n);return failure==n ? -530-n : 0; }
static void logging(void *ctx,int level,const char *fmt,va_list args)
{ printf(" log%d[",level);vprintf(fmt,args);putchar(']'); }
void probe_ff_cbs_fragment_reset(CodedBitstreamFragment *frag) { frag->nb_units=0;event(1); }
int probe_ff_cbs_read_packet(CodedBitstreamContext *ctx,CodedBitstreamFragment *frag,const AVPacket *p)
{ frag->nb_units=count;return event(2); }
int probe_ff_vvc_decode_aps(VVCParamSets *ps,const CodedBitstreamUnit *u)
{ printf(" aps%td",u-units);return event(3); }
int probe_ff_vvc_sei_decode(VVCSEI *sei,const H266RawSEI *m,const VVCFrameContext *fc)
{ return event(4); }
void probe_ff_vvc_report_frame_finished(VVCFrame *ref){ printf(" reported%d",ref==&reference); }
int probe_slices_realloc(VVCFrameContext *fc){return event(5);}
int probe_ff_vvc_decode_frame_ps(VVCFrameContext *fc,VVCContext *s){return event(6);}
int probe_frame_context_setup(VVCFrameContext *fc,VVCContext *s){return event(7);}
int probe_ff_get_format(AVCodecContext *ctx,const enum AVPixelFormat *fmts)
{
    printf(" format(%d,%d,%d;",ctx->coded_width,ctx->coded_height,ctx->sw_pix_fmt);
    for (unsigned i=0;fmts[i]!=AV_PIX_FMT_NONE;i++)printf("%d,",fmts[i]);
    putchar(')');return event(8)<0 ? AV_PIX_FMT_NONE:fmts[0];
}
int probe_ff_vvc_decode_sh(VVCSH *header,const VVCFrameParamSets *ps,const CodedBitstreamUnit *u)
{ header->r=&sh;printf(" header%td",u-units);return event(9); }
int probe_frame_start(VVCContext *s,VVCFrameContext *fc,SliceContext *sc)
{ fc->ref=&reference;return event(10); }
int probe_ff_vvc_slice_rpl(VVCContext *s,VVCFrameContext *fc,SliceContext *sc){return event(11);}
void probe_smvd_ref_idx(const VVCFrameContext *fc,SliceContext *sc){event(12);}
int probe_slice_init_entry_points(SliceContext *sc,VVCFrameContext *fc,const H2645NAL *nal,const CodedBitstreamUnit *u)
{ printf(" point%td/%td",nal-nals,u-units);return event(13); }
int probe_hw_start(AVCodecContext *ctx,AVBufferRef *buf,const uint8_t *data,uint32_t size)
{ printf(" hwstart%d/%u",buf==pkt.buf,size);return event(14); }
int probe_hw_slice(AVCodecContext *ctx,const uint8_t *data,uint32_t size)
{ printf(" hwslice%td/%u",data-nal_bytes,size);return event(15); }

static void run(int pattern, int omit_first)
{
    const unsigned setup[6][6]={{14,15,16,19,20,23},{21,17,0,24,1,22},{4,5,6,11,12,13},
                                 {0,1,2,3,23,24},{7,8,9,10,17,18},{19,22,24,23,21,15}};
    count=omit_first ? 1:6;
    f.nb_slices=omit_first;f.ref=&reference;
    d.eos=pattern&1;d.last_eos=3;d.temporal_id=9;d.vcl_unit_type=VVC_EOB_NUT;
    av.coded_width=pattern%3?31:29;av.coded_height=25;av.width=av.height=-9;
    av.sw_pix_fmt=pattern%4?AV_PIX_FMT_YUV420P:AV_PIX_FMT_NONE;av.pix_fmt=AV_PIX_FMT_NONE;
    sps.pix_fmt=(enum AVPixelFormat[]){AV_PIX_FMT_YUV420P,AV_PIX_FMT_YUV420P10,AV_PIX_FMT_GRAY8}[pattern%3];
    sps.hshift[CHROMA]=(pattern/2)%2;sps.vshift[CHROMA]=(pattern/3)%2;
    raw_pps.pps_conf_win_left_offset=pattern%5;raw_pps.pps_conf_win_top_offset=1;
    raw_pps.pps_conf_win_right_offset=2;raw_pps.pps_conf_win_bottom_offset=pattern%3;
    av.hwaccel=(pattern%2) ? (const AVHWAccel *)(uintptr_t)2:NULL;
    sh.sh_slice_type=pattern%3;
    for(int i=0;i<count;i++) {
        units[i].type=omit_first?VVC_TRAIL_NUT:setup[pattern%6][i];
        nals[i].type=i%2 ? units[i].type:VVC_RASL_NUT;
        nals[i].nuh_layer_id=(pattern%11==0 && i==3);
        nals[i].temporal_id=1+(i+pattern)%3;
        nals[i].raw_data=nal_bytes+i;nals[i].raw_size=i+12;
    }
    printf("access %d %d %d",pattern,failure,omit_first);
    int ret=decode_nal_units(&d,&f,&pkt);
    printf(" => %d slices%d eos%d/%d time%d vcl%d ref%d fmt%d/%d/%d/%d\n",ret,
           f.nb_slices,d.eos,d.last_eos,d.temporal_id,d.vcl_unit_type,f.ref!=NULL,
           av.pix_fmt,av.sw_pix_fmt,av.width,av.height);
    for(int i=0;i<4;i++)av_refstruct_unref(&slices[i].ref);
}
int main(int argc,char **argv)
{
    av_log_set_level(AV_LOG_DEBUG);av_log_set_callback(logging);
    d.avctx=&av;d.cbc=&cbs;cbs.priv_data=&raw;raw.common.read_packet.nals=nals;d.current_frame.units=units;
    f.log_ctx=NULL;f.slices=sp;f.ps.sps=&sps;f.ps.pps=&pps;pps.r=&raw_pps;pps.width=31;pps.height=25;
    for(int i=0;i<4;i++)sp[i]=&slices[i];
    for(int i=0;i<8;i++)units[i].content_ref=av_refstruct_allocz(1);
    pkt.buf=av_buffer_alloc(1);
    if(argc==2 && !strcmp(argv[1],"missing")) {failure=0;run(1,1);}
    else for(int p=1;p<=36;p++)for(failure=0;failure<=15;failure++)run(p,0);
    for(int i=0;i<8;i++)av_refstruct_unref(&units[i].content_ref);
    av_buffer_unref(&pkt.buf);return 0;
}
