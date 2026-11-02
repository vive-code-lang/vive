#include <fenv.h>
static int64_t front_time = INT64_MIN;
static _Thread_local SDL_mutex *front_mutex;
static _Thread_local int front_locked;
static int front_stamps, front_presents, front_released;
static FILE *front_pixels;

static int64_t front_now(void)
{
    return front_time == INT64_MIN ? av_gettime_relative() : front_time;
}

static int front_lock(SDL_mutex *mutex)
{
    int ret = SDL_LockMutex(mutex);
    if (!ret && mutex == front_mutex)
        ++front_locked;
    return ret;
}

static int front_unlock(SDL_mutex *mutex)
{
    if (mutex == front_mutex)
        --front_locked;
    return SDL_UnlockMutex(mutex);
}

static void front_stamp(double pts, int serial)
{
    if (front_time != INT64_MIN) {
        printf("stamp\t%d\t%d\t%016"PRIx64"\n", front_locked, serial, av_double2int(pts));
        ++front_stamps;
    }
}

static void front_note_present(void);

static void front_present(SDL_Renderer *renderer)
{
    if (front_time != INT64_MIN) {
        unsigned char pixels[32 * 16 * 4];
        if (SDL_RenderReadPixels(renderer, NULL, SDL_PIXELFORMAT_RGBA32, pixels, 32 * 4) < 0)
            abort();
        if (fwrite(pixels, sizeof(pixels), 1, front_pixels) != 1)
            abort();
        ++front_presents;
    }
    else front_note_present();
    SDL_RenderPresent(renderer);
}
#define av_gettime_relative front_now
#define SDL_LockMutex front_lock
#define SDL_UnlockMutex front_unlock
#define SDL_RenderPresent front_present
