/* Exercise the original file-static function with real SDL resources. */
int embedded_ffplay_main(int argc, char **argv);
#define main embedded_ffplay_main
#include BG_FFPLAY_SOURCE
#undef main
#include <valgrind/callgrind.h>

static int draw_reference(SDL_Renderer *r, const SDL_Rect *rect, int kind,
                          int blended, const uint8_t *c)
{
    if (!blended) return 0;
    if (kind == VIDEO_BACKGROUND_COLOR) {
        SDL_SetRenderDrawColor(r, c[0], c[1], c[2], c[3]);
        if (rect->w && rect->h) SDL_RenderFillRect(r, rect);
    } else if (kind == VIDEO_BACKGROUND_TILES) {
        /* Build independent cells according to row/column parity. */
        for (int y=0,row=0; y<rect->h; y+=64,row++)
            for (int x=0,col=0; x<rect->w; x+=64,col++) {
                SDL_Rect cell={rect->x+x,rect->y+y,
                               FFMIN(64,rect->w-x),FFMIN(64,rect->h-y)};
                uint8_t gray=((row+col)%2) ? 222 : 237;
                SDL_SetRenderDrawColor(r,gray,gray,gray,255);
                SDL_RenderFillRect(r,&cell);
            }
    }
    return 0;
}

static int same_pixels(SDL_Renderer *left, SDL_Renderer *right, int w, int h)
{
    size_t bytes=(size_t)w*h*4;
    uint8_t *l=malloc(bytes),*r=malloc(bytes);
    int a=SDL_RenderReadPixels(left,NULL,SDL_PIXELFORMAT_RGBA32,l,w*4);
    int b=SDL_RenderReadPixels(right,NULL,SDL_PIXELFORMAT_RGBA32,r,w*4);
    int same=a==0 && b==0 && !memcmp(l,r,bytes);
    free(l);free(r);
    return same;
}

static void clear_surface(SDL_Renderer *r)
{
    SDL_SetRenderDrawColor(r,4,17,93,255);
    SDL_RenderClear(r);
}

int main(int argc,char **argv)
{
    if (SDL_Init(SDL_INIT_VIDEO)<0) return 2;
    const int width=269,height=209;
    SDL_Surface *surface=SDL_CreateRGBSurfaceWithFormat(0,width,height,32,SDL_PIXELFORMAT_RGBA32);
    SDL_Surface *expected=SDL_CreateRGBSurfaceWithFormat(0,width,height,32,SDL_PIXELFORMAT_RGBA32);
    renderer=SDL_CreateSoftwareRenderer(surface);
    SDL_Renderer *oracle=SDL_CreateSoftwareRenderer(expected);
    VideoState *is=av_mallocz(sizeof(*is));
    SDL_Texture *t=SDL_CreateTexture(renderer,SDL_PIXELFORMAT_RGBA32,SDL_TEXTUREACCESS_STREAMING,73,71);
    if (!surface||!expected||!renderer||!oracle||!t||!is) return 3;
    const SDL_Rect areas[]={
        {17,19,173,153},{-19,-13,139,133},{209,163,119,96},
        {4,7,64,64},{7,5,65,63},{-1,-2,1,1},{20,17,0,3},{17,23,5,0},
        {5,5,-1,8},{2,8,9,-2},{0,0,width,height}
    };
    memcpy(is->render_params.video_background_color,(uint8_t[]){17,93,183,109},4);
    if (argc>1 && !strcmp(argv[1],"cost")) {
        int kind=atoi(argv[2]), rounds=atoi(argv[3]); is->vid_texture=t;
        is->render_params.target_rect=areas[0];is->render_params.video_background_type=kind;
        SDL_SetTextureBlendMode(t,SDL_BLENDMODE_BLEND);
        CALLGRIND_ZERO_STATS;CALLGRIND_START_INSTRUMENTATION;
        for (int i=0;i<rounds;i++) {
            if (kind==VIDEO_BACKGROUND_NONE) SDL_SetTextureBlendMode(t,SDL_BLENDMODE_BLEND);
            draw_video_background(is);
        }
        CALLGRIND_STOP_INSTRUMENTATION;CALLGRIND_DUMP_STATS;
        draw_reference(oracle,&areas[0],kind,1,is->render_params.video_background_color);
        if(!same_pixels(renderer,oracle,width,height)) return 4;
    } else {
        for (unsigned a=0;a<FF_ARRAY_ELEMS(areas);a++) for(int kind=0;kind<4;kind++)
            for(int blend=0;blend<4;blend++) {
                clear_surface(renderer);clear_surface(oracle);
                SDL_BlendMode initial=blend==0?SDL_BLENDMODE_NONE:blend==1?SDL_BLENDMODE_BLEND:SDL_BLENDMODE_ADD;
                SDL_SetTextureBlendMode(t,initial);
                is->vid_texture=blend==3?NULL:t; is->render_params.target_rect=areas[a];
                is->render_params.video_background_type=kind;
                draw_video_background(is);
                draw_reference(oracle,&areas[a],kind,blend==1,is->render_params.video_background_color);
                SDL_BlendMode terminal=-1;SDL_GetTextureBlendMode(t,&terminal);
                int want=kind==VIDEO_BACKGROUND_NONE && blend==1 ? SDL_BLENDMODE_NONE : initial;
                int same=same_pixels(renderer,oracle,width,height);
                printf("row %u %d %d pixels=%d texture=%d expected=%d\n",a,kind,blend,same,(int)terminal,want);
                if (areas[a].w<0 || areas[a].h<0) {
                    /* SDL has observable behavior for negative native rectangles.
                     * Compare those real surfaces across the two issuers directly. */
                    FILE *f=fopen("native-negative-extents.rgba","ab");
                    uint8_t *rgba=malloc(width*height*4);
                    if (!f || !rgba || SDL_RenderReadPixels(renderer,NULL,SDL_PIXELFORMAT_RGBA32,rgba,width*4)<0) return 9;
                    fwrite(rgba,1,width*height*4,f);fclose(f);free(rgba);
                } else if (!same) return 5;
                if (terminal!=want) return 6;
            }
#if CONFIG_LIBVIVE_FFPLAY_BACKGROUND
        /* In normal C this passed-by-address field is always exactly four bytes. */
        for(int n=0;n<5;n++){
            SDL_SetTextureBlendMode(t,SDL_BLENDMODE_BLEND);is->vid_texture=t;
            is->render_params.video_background_type=VIDEO_BACKGROUND_COLOR;
            clear_surface(renderer);
            bool ok=vive_play_background_draw((uintptr_t)is,is->render_params.video_background_color,n,
                        SDL_BLENDMODE_BLEND,VIDEO_BACKGROUND_TILES,VIDEO_BACKGROUND_COLOR,VIDEO_BACKGROUND_NONE,64);
            if (ok!=(n==4)) return 7;
            /* With a nonblended texture short color views are never read. */
            SDL_SetTextureBlendMode(t,SDL_BLENDMODE_NONE);
            if (!vive_play_background_draw((uintptr_t)is,is->render_params.video_background_color,n,
                        SDL_BLENDMODE_BLEND,VIDEO_BACKGROUND_TILES,VIDEO_BACKGROUND_COLOR,VIDEO_BACKGROUND_NONE,64)) return 8;
            printf("view %d solid=%d opaque=1\n",n,ok);
        }
#endif
    }
    SDL_DestroyTexture(t);av_free(is);SDL_DestroyRenderer(oracle);SDL_DestroyRenderer(renderer);
    SDL_FreeSurface(expected);SDL_FreeSurface(surface);SDL_Quit();
    return 0;
}
