/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Run the actual FFplay filter builder and encode its graph order and first
 * filtered image. The runner compares the entire stock and Surface output. */
int ffplay_program_main(int,char **);
#define main ffplay_program_main
#include VIVE_FFPLAY_SOURCE
#undef main
#include "libavutil/display.h"
#include "libavutil/imgutils.h"
#include <assert.h>

static void matrix(uint8_t *data,double degrees,int horizontal,int vertical) {
    av_display_rotation_set((int32_t *)data,degrees);
    av_display_matrix_flip((int32_t *)data,horizontal,vertical);
}
static void run_case(int i,double angle,int frame_matrix,int stream_matrix,int horizontal,int vertical,const char *chain) {
    VideoState *s=calloc(1,sizeof(*s));AVFilterGraph *g=avfilter_graph_alloc();AVFrame *f=av_frame_alloc();
    s->ic=avformat_alloc_context();s->video_st=avformat_new_stream(s->ic,NULL);
    assert(g && f && s->video_st);
    AVCodecParameters *c=s->video_st->codecpar;c->codec_type=AVMEDIA_TYPE_VIDEO;c->width=16;c->height=12;
    c->sample_aspect_ratio=(AVRational){1,1};s->video_st->time_base=(AVRational){1,25};
    s->video_st->avg_frame_rate=(AVRational){25,1};
    f->format=AV_PIX_FMT_YUV420P;f->width=16;f->height=12;f->pts=3;f->sample_aspect_ratio=(AVRational){1,1};
    assert(av_frame_get_buffer(f,0)==0);
    for(int p=0;p<3;p++) for(int y=0;y<(p?6:12);y++) for(int x=0;x<(p?8:16);x++)
        f->data[p][y*f->linesize[p]+x]=(uint8_t)(19+17*x+7*y+39*p);
    if(stream_matrix) {
        AVPacketSideData *sd=av_packet_side_data_new(&c->coded_side_data,&c->nb_coded_side_data,
                                      AV_PKT_DATA_DISPLAYMATRIX,9*sizeof(int32_t),0);
        assert(sd);matrix(sd->data,frame_matrix?angle+90:angle,horizontal,vertical);
    }
    if(frame_matrix) {
        AVFrameSideData *sd=av_frame_new_side_data(f,AV_FRAME_DATA_DISPLAYMATRIX,9*sizeof(int32_t));
        assert(sd);matrix(sd->data,angle,horizontal,vertical);
    }
    autorotate=i!=8;
    av_dict_set(&sws_dict,"sws_flags","neighbor",0);
    av_dict_set(&sws_dict,"threads","1",0);
    int rc=configure_video_filters(g,s,chain,f);
    printf("case %d status %d options %s filters %u\n",i,rc,g->scale_sws_opts?g->scale_sws_opts:"",g->nb_filters);
    for(unsigned j=0;j<g->nb_filters;j++)printf("%s %s\n",g->filters[j]->filter->name,g->filters[j]->name);
    if(rc>=0) {
        AVFrame *out=av_frame_alloc();assert(out);
        assert(av_buffersrc_add_frame(s->in_video_filter,f)==0);
        assert(av_buffersink_get_frame(s->out_video_filter,out)==0);
        int bytes=av_image_get_buffer_size(out->format,out->width,out->height,1);
        uint8_t *data=av_malloc(bytes);
        assert(data && av_image_copy_to_buffer(data,bytes,(const uint8_t *const *)out->data,
                         out->linesize,out->format,out->width,out->height,1)==bytes);
        printf("image %d %d %d %"PRId64" %d\n",out->format,out->width,out->height,out->pts,bytes);
        assert(fwrite(data,1,bytes,stdout)==(size_t)bytes);
        av_free(data);av_frame_free(&out);
    }
    av_dict_free(&sws_dict);avfilter_graph_free(&g);av_frame_free(&f);avformat_free_context(s->ic);free(s);
}
int main(void) {
    SDL_SetMainReady();assert(SDL_Init(SDL_INIT_VIDEO)==0);
    SDL_Window *window=SDL_CreateWindow("filters",0,0,16,12,0);assert(window);
    renderer=SDL_CreateRenderer(window,-1,0);assert(renderer && SDL_GetRendererInfo(renderer,&renderer_info)==0);
    run_case(0,0,0,0,0,0,NULL);run_case(1,90,1,0,0,0,NULL);run_case(2,180,0,1,0,0,NULL);
    run_case(3,270,1,1,1,0,NULL);run_case(4,27,0,1,0,0,NULL);run_case(5,0,1,0,0,1,NULL);
    run_case(6,90,1,0,0,0,"hflip,vflip");run_case(7,0,0,0,0,0,"filter_name_does_not_exist");
    run_case(8,90,1,0,0,0,NULL);
    SDL_DestroyRenderer(renderer);SDL_DestroyWindow(window);SDL_Quit();return 0;
}
