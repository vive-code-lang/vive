/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Registered decoder callbacks with observable resource and worker services. */
#include <stdio.h>
#include <inttypes.h>
static VVCContext dec;
static AVCodecContext av;
static AVFrame *out;
static AVPacket packet;
static int failure, cpus, available, image_mask, dpb_output, invalid_slot, positive_wait;
static VVCFrame current_ref;
static struct VVCFrameThread *const fake_thread = (void *)(uintptr_t)41;

static int status(int n) { printf(" %d",n); return failure==n ? -700-n : 0; }
static int index_of(const VVCFrameContext *f)
{
    intptr_t left=(intptr_t)(uintptr_t)f, right=(intptr_t)(uintptr_t)dec.fcs;
    return (int)((left-right)/(intptr_t)sizeof(*f));
}
static void log_message(void *ctx, int level, const char *fmt, va_list args)
{
    printf(" log%d[",level); vprintf(fmt,args); putchar(']');
}
int probe_av_cpu_count(void) { return cpus; }
int probe_ff_cbs_init(CodedBitstreamContext **ctx, enum AVCodecID id, void *log)
{
    int r=status(1); if (!r) *ctx=(void *)(uintptr_t)19; return r;
}
int probe_ff_cbs_read_extradata_from_codec(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag,
                                           const AVCodecContext *context) { return status(2); }
void *probe_av_calloc(size_t n, size_t size)
{
    printf(" alloc%zu",n); return status(3) ? NULL : av_calloc(n,size);
}
int probe_frame_context_init(VVCFrameContext *fc, AVCodecContext *ctx)
{
    printf(" init%d",index_of(fc));return index_of(fc)==1 && failure==4 ? -704 : 0;
}
struct FFExecutor *probe_ff_vvc_executor_alloc(VVCContext *s, int n)
{
    printf(" workers%d",n);return status(5)?NULL:(struct FFExecutor *)(uintptr_t)7;
}
int probe_ff_vvc_frame_wait(VVCContext *s, VVCFrameContext *fc)
{
    int i=index_of(fc);printf(" wait%d",i);
    if (i<0 || i>=s->nb_fcs) { invalid_slot=1; return -977; }
    return positive_wait ? 1 : status(6);
}
int probe_frame_end(VVCContext *s, VVCFrameContext *fc)
{
    printf(" finish%d",index_of(fc));return status(7);
}
int probe_ff_vvc_output_frame(VVCContext *s,VVCFrameContext *fc,AVFrame *output,int prior,int flush)
{
    printf(" dpb%d/%d/%d",index_of(fc),prior,flush);return failure==8 ? -708 : dpb_output;
}
int probe_decode_nal_units(VVCContext *s,VVCFrameContext *fc,AVPacket *raw)
{
    printf(" units%d/%d/%"PRIu64,index_of(fc),fc->nb_slices,fc->decode_order);
    fc->ft=(available&1)?(void *)fake_thread:NULL;
    fc->ref=(available&2)?&current_ref:NULL;
    return status(9);
}
int probe_hardware(AVCodecContext *avctx) {return status(10);}
int probe_ff_vvc_frame_submit(VVCContext *s,VVCFrameContext *fc)
{
    printf(" submit%d",index_of(fc));return status(11);
}
void probe_ff_vvc_report_frame_finished(VVCFrame *frame) { printf(" report%d",frame==&current_ref); }
void probe_ff_vvc_unref_frame(VVCFrameContext *fc,VVCFrame *r,int flags)
{
    printf(" drop%d/%d/%d",index_of(fc),r==&current_ref,flags);
}
void probe_ff_vvc_sei_reset(VVCSEI *sei)
{
    VVCFrameContext *fc=(VVCFrameContext *)((uint8_t*)sei - offsetof(VVCFrameContext,sei));
    printf(" reset%d",index_of(fc));
}
void probe_ff_vvc_flush_dpb(VVCFrameContext *fc) { printf(" clear%d",index_of(fc)); }
void probe_ff_cbs_fragment_free(CodedBitstreamFragment *f) { printf(" fragment"); }
void probe_ff_vvc_executor_free(struct FFExecutor **exec) { printf(" executor%d",*exec!=NULL);*exec=NULL; }
void probe_frame_context_free(VVCFrameContext *fc) { printf(" free%d",index_of(fc)); }
void probe_av_free(void *p) { printf(" free-array"); av_free(p); }
void probe_ff_h274_hash_freep(H274HashContext **hash) { printf(" digest"); }
void probe_ff_vvc_ps_uninit(VVCParamSets *ps) { printf(" parameters"); }
void probe_ff_cbs_close(CodedBitstreamContext **ctx) { printf(" close-cbs%d",*ctx!=NULL);*ctx=NULL; }

static void opens(void)
{
    for (unsigned p=0;p<24;p++) for (failure=0;failure<=5;failure++) {
        memset(&dec,0,sizeof(dec));av.priv_data=&dec;
        cpus=(int[]){1,3,16,20}[p%4];
        av.flags=(p&4)?AV_CODEC_FLAG_LOW_DELAY:0;
        av.thread_count=(int[]){0,1,7}[(p/2)%3];
        av.extradata=(p%4)?(uint8_t *)(uintptr_t)7:NULL;
        av.extradata_size=(p%3)?1:0;
        printf("open %u %d",p,failure);
        int r=ff_vvc_decoder.init(&av);
        printf(" => %d ring%d eos%d recovered%d",r,dec.nb_fcs,dec.eos,dec.gdr_recovery_point_poc==INV_POC);
        ff_vvc_decoder.close(&av);putchar('\n');
    }
}
static void slots(int size)
{
    memset(&dec,0,sizeof(dec));dec.avctx=&av;av.priv_data=&dec;
    dec.fcs=av_calloc(size,sizeof(*dec.fcs));dec.nb_fcs=size;
    for(int i=0;i<size;i++) {
        dec.fcs[i].output_frame=av_frame_alloc();
        if(image_mask&(1<<i)) {
            dec.fcs[i].output_frame->buf[0]=av_buffer_alloc(1);
            dec.fcs[i].output_frame->pts=31+i;
        }
    }
}
static void free_slots(void)
{
    for(int i=0;i<dec.nb_fcs;i++) av_frame_free(&dec.fcs[i].output_frame);
    av_free(dec.fcs);av_frame_unref(out);
}
static void traffic(void)
{
    for(unsigned p=0;p<72;p++) {
        for(failure=0;failure<10;failure++) {
            image_mask=p%8;available=p%4;dpb_output=p&1;positive_wait=p%17==7;
            int n=(int[]){1,3,5}[p%3];slots(n);
            dec.nb_frames=9+(p%10);dec.nb_delayed=(p/5)%n;dec.eos=0;dec.ps.sps_id_used=37;
            av.hwaccel=(p%5==0)?(const AVHWAccel *)(uintptr_t)3:NULL;
            packet.size=(p%4==0)?0:418;
            int got=0;printf("packet %u %d",p,failure);
            int r=ff_vvc_decoder.cb.decode(&av,out,&got,&packet);
            printf(" => %d %d/%"PRId64" %"PRIu64"/%d\n",r,got,out->pts,dec.nb_frames,dec.nb_delayed);
            printf("flush %u %d",p,failure);
            ff_vvc_decoder.flush(&av);
            printf(" => %d %d %d\n",dec.nb_delayed,dec.eos,dec.ps.sps_id_used);
            free_slots();
        }
    }
}
static void repairs(void)
{
    /* Keep the oldest wait fallible to observe the computed index before any
       access to the selected frame in unmodified FFmpeg. */
    const uint64_t orders[]={UINT64_C(2147483648),UINT64_C(2147483651),UINT64_C(4294967297),
                             UINT64_C(9223372036854775813)};
    image_mask=0;available=3;positive_wait=0;
    for(unsigned k=0;k<4;k++) {
        slots(5);dec.nb_frames=orders[k];dec.nb_delayed=1;packet.size=0;failure=6;int got=0;
        printf("long %"PRIu64" expected%u",orders[k],(unsigned)((orders[k]-1)%5));
        int r=ff_vvc_decoder.cb.decode(&av,out,&got,&packet);
        printf(" => %d outside%d\n",r,invalid_slot);invalid_slot=0;free_slots();
    }
    for(unsigned hw=0;hw<2;hw++) {
        slots(3);av.hwaccel=hw?(const AVHWAccel *)(uintptr_t)5:NULL;
        packet.size=229;failure=hw?10:11;int got=0;
        printf("refusal %u",hw);
        int r=ff_vvc_decoder.cb.decode(&av,out,&got,&packet);
        printf(" => %d %"PRIu64"/%d\n",r,dec.nb_frames,dec.nb_delayed);free_slots();
    }
}
int main(int argc,char **argv)
{
    av_log_set_level(AV_LOG_DEBUG);av_log_set_callback(log_message);
    out=av_frame_alloc();
    if(argc==2 && !strcmp(argv[1],"repairs")) repairs();
    else { opens();traffic(); }
    av_frame_free(&out);return 0;
}
