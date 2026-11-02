"""Observe the original FFplay visualization and SDL subtitle release points."""

def visual(code, actors):
    display = 'static void video_display(VideoState *is)\n{\n'
    code = once(code, display, 'static int vis_actor_present(VideoState *is);\n'+display+'    if (vis_actor_present(is)) return;\n')
    main = 'int main(int argc, char **argv)'
    code = once(code, main, 'int vis_original_main(int argc, char **argv);\nint vis_original_main(int argc, char **argv)')
    return code+f'\n#include "{actors}/visual-clock.c"\n'


def once(s,a,b):
    if s.count(a) != 1:
        raise ValueError(f'FFplay registration expected one {a!r}')
    return s.replace(a,b)
def retirement(code, out, link):
    code=once(code,'static void frame_queue_unref_item(Frame *vp)\n{\n    av_frame_unref(vp->frame);\n    avsubtitle_free(&vp->sub);',
        '#include "subtitle-retirement-cost.h"\n\nstatic void frame_queue_unref_item(Frame *vp)\n{\n    av_frame_unref(vp->frame);\n    s38_before_free(vp);\n    avsubtitle_free(&vp->sub);\n    s38_after_free(vp);')
    # First-stage upload has its own S27 path. Observe only the consumer's release.
    start=code.index('                while (frame_queue_nb_remaining(&is->subpq) > 0) {')
    end=code.index('                        frame_queue_next(&is->subpq);',start)+len('                        frame_queue_next(&is->subpq);')
    body=code[start:end]
    body=once(body,'if (subtitle_expired(is, sp, sp2))','if (s38_decision(is, sp, sp2, subtitle_expired(is, sp, sp2)))')
    body=once(body,'SDL_LockTexture(is->sub_texture, (SDL_Rect *)sub_rect, (void **)&pixels, &pitch)',
        's38_texture_lock(is, sub_rect, &pixels, &pitch)')
    body=once(body,'clear_subtitle_rect(pixels, pitch, sub_rect);','clear_subtitle_rect(pixels, pitch, sub_rect);\n                                    s38_erased(pixels, pitch, sub_rect);')
    body=once(body,'SDL_UnlockTexture(is->sub_texture);','s38_texture_unlock(is);')
    body=once(body,'frame_queue_next(&is->subpq);','s38_advance(&is->subpq, frame_queue_next);')
    updated=code[:start]+body+code[end:]
    filename='ffplay_subtitle_retirement_vive.h'
    if link is None:
        return updated
    c=(link/filename).read_text()
    c=once(c,'if (!subtitle_expired(r->is, r->frame, next))',
        'if (!s38_decision(r->is, r->frame, next, subtitle_expired(r->is, r->frame, next)))')
    c=once(c,'SDL_LockTexture(r->is->sub_texture, (SDL_Rect *)r->rect, (void **)&r->pixels, &r->pitch)',
        's38_texture_lock(r->is, r->rect, &r->pixels, &r->pitch)')
    c=once(c,'clear_subtitle_rect(r->pixels, r->pitch, r->rect);',
        'clear_subtitle_rect(r->pixels, r->pitch, r->rect);\n    s38_erased(r->pixels, r->pitch, r->rect);')
    c=once(c,'SDL_UnlockTexture(r->is->sub_texture);','s38_texture_unlock(r->is);')
    c=once(c,'frame_queue_next(&r->is->subpq);','s38_advance(&r->is->subpq, frame_queue_next);')
    (out/filename).write_text(c);return updated
