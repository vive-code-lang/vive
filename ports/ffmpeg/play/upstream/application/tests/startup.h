/* Test both real main programs with identical SDL/driver observations. */
static int app_fake_vk;
static VideoState app_fake_state;
static int app_mode(const char *s) { const char *v=getenv("VIVE_APP_MODE");return v&&!strcmp(v,s); }
static void app_mark(const char *step,int value) {
    FILE *f=fopen(getenv("VIVE_APP_TRACE"),"a");if(!f)abort();
    fprintf(f,"%s %d\n",step,value);fclose(f);
}
static int app_init(Uint32 f) {
    app_mark("init",f);
    if(app_mode("init-failure")){SDL_SetError("injected init failure");return -1;}
    return SDL_Init(f);
}
static int app_env(const char *k,const char *v,int o) {
    if(!strcmp(k,"SDL_AUDIO_ALSA_SET_BUFFER_SIZE"))app_mark("ALSA buffer",atoi(v));
    return SDL_setenv(k,v,o);
}
static Uint8 app_ignore(Uint32 t,int state){app_mark("ignore",t);return SDL_EventState(t,state);}
static VkRenderer *app_acquire(void) {
    const char *mode=getenv("VIVE_APP_MODE");app_mark("acquire Vulkan",0);
    if(mode&&!strncmp(mode,"vulkan-",7))return (VkRenderer*)&app_fake_vk;
    return app_mode("unavailable")?NULL:vk_get_renderer();
}
static SDL_Window *app_window(const char *name,int x,int y,int w,int h,Uint32 f) {
    app_mark("window",f);
    if(app_mode("window-failure")){SDL_SetError("injected window failure");return NULL;}
#if SDL_VERSION_ATLEAST(2,0,6)
    if(vk_renderer==(VkRenderer*)&app_fake_vk)f&=~SDL_WINDOW_VULKAN;
#endif
    return SDL_CreateWindow(name,x,y,w,h,f);
}
static SDL_Renderer *app_renderer(SDL_Window *w,int index,Uint32 flags) {
    app_mark("renderer",flags);
    if(app_mode("renderer-failure")){SDL_SetError("injected renderer failure");return NULL;}
    return SDL_CreateRenderer(w,index,app_mode("accelerated-success")?0:flags);
}
static int app_info(SDL_Renderer *r,SDL_RendererInfo *i) {
    int ret=SDL_GetRendererInfo(r,i);
    if(app_mode("no-textures"))i->num_texture_formats=0;
    if(app_mode("info-failure")){memset(i,0,sizeof(*i));ret=-1;}
    app_mark("info",ret);return ret;
}
static int app_create_vk(VkRenderer *r,SDL_Window *w,AVDictionary *options) {
    app_mark("create Vulkan",av_dict_count(options));
    if(r!=(VkRenderer*)&app_fake_vk)return vk_renderer_create(r,w,options);
    return app_mode("vulkan-failure")?AVERROR_EXTERNAL:0;
}
static void app_cleanup(VideoState *s) {
    app_mark("cleanup",s!=NULL);
    if(vk_renderer==(VkRenderer*)&app_fake_vk)vk_renderer=NULL;
    do_exit(s);
}
static VideoState *app_stream(const char *name,const AVInputFormat *f) {
    app_mark("open input",0);return app_mode("input-failure")?NULL:&app_fake_state;
}
static void app_dispatch(VideoState *s){app_mark("events",s==&app_fake_state);app_cleanup(NULL);}
#define SDL_Init(f) app_init(f)
#define SDL_setenv(k,v,o) app_env(k,v,o)
#define SDL_EventState(t,s) app_ignore(t,s)
#define vk_get_renderer() app_acquire()
#define SDL_CreateWindow(n,x,y,w,h,f) app_window(n,x,y,w,h,f)
#define SDL_CreateRenderer(w,i,f) app_renderer(w,i,f)
#define SDL_GetRendererInfo(r,i) app_info(r,i)
#define vk_renderer_create(r,w,d) app_create_vk(r,w,d)
#define stream_open(n,f) app_stream(n,f)
#define event_loop(s) app_dispatch(s)
#define do_exit(s) app_cleanup(s)
