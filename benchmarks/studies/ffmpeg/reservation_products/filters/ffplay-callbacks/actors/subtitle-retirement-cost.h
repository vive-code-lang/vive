#include <valgrind/callgrind.h>
#include <stdio.h>
/* Count only the first genuinely uploaded, expired two-rectangle PGS subtitle.
   The native player still receives, clears, advances and frees the subtitle. */
static _Thread_local int s38_measuring,s38_measured,s38_attempts,s38_zeroes,s38_unlocked;
static _Thread_local int s38_sizes[2][3];
static int s38_decision(VideoState *is, Frame *frame, Frame *next, int expire)
{
    if (expire && !s38_measured && frame->uploaded && frame->sub.num_rects==2) {
        for(int i=0;i<2;i++) {
            AVSubtitleRect *r=frame->sub.rects[i];
            s38_sizes[i][0]=r->w;s38_sizes[i][1]=r->h;
#ifdef FFPLAY_RETIRE_PROOF
            FILE *output = fopen("decoded.indices", "ab");
            if (!output) abort();
            for (int y = 0; y < r->h; ++y)
                if (fwrite(r->data[0] + y * r->linesize[0], 1, r->w, output) != r->w) abort();
            fclose(output);
#endif
        }
        s38_measuring=1;
        CALLGRIND_ZERO_STATS;
        CALLGRIND_TOGGLE_COLLECT;
    }
    return expire;
}
static int s38_texture_lock(VideoState *is,AVSubtitleRect *r,uint8_t **p,int *pitch)
{
    int status=SDL_LockTexture(is->sub_texture,(SDL_Rect *)r,(void **)p,pitch);
    if(s38_measuring && s38_attempts<2)s38_sizes[s38_attempts++][2]=status?0:*pitch;
    return status;
}
static void s38_erased(uint8_t *p,int pitch,const AVSubtitleRect *r)
{
    if(s38_measuring) {
        ++s38_zeroes;
#ifdef FFPLAY_RETIRE_PROOF
        FILE *output = fopen("cleared.bgra", "ab");
        if (!output) abort();
        for (int y = 0; y < r->h; ++y)
            if (fwrite(p + y * pitch, 4, r->w, output) != r->w) abort();
        fclose(output);
#endif
    }
}
static void s38_texture_unlock(VideoState *is)
{
    SDL_UnlockTexture(is->sub_texture);
    if(s38_measuring)++s38_unlocked;
}
static void s38_before_free(Frame *r) {}
static void s38_after_free(Frame *r)
{
#ifdef FFPLAY_RETIRE_PROOF
    if (s38_measuring && (r->sub.num_rects || r->sub.rects)) abort();
#endif
}
static void s38_advance(FrameQueue *q,void (*next)(FrameQueue *))
{
    next(q);
    if(s38_measuring) {
        CALLGRIND_TOGGLE_COLLECT;
        CALLGRIND_DUMP_STATS_AT("FFplay first physical PGS retirement");
        s38_measuring=0;s38_measured=1;
        FILE *f=fopen("counted.tsv","w");
        if(!f)abort();
        fprintf(f,"%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n",s38_attempts,s38_zeroes,s38_unlocked,
                s38_sizes[0][0],s38_sizes[0][1],s38_sizes[0][2],s38_sizes[1][0],s38_sizes[1][1],s38_sizes[1][2]);
        fclose(f);
    }
}
