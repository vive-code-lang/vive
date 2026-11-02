"""Apply the original picture-front observer to the registered FFplay translation unit."""


def source(text, actors):
    def insert(old, new):
        nonlocal text
        if text.count(old) != 1:
            raise ValueError(f'picture-front probe expected one {old!r}')
        text = text.replace(old, new)

    entry = 'static int opt_add_vfilter('
    insert(entry, f'#include "{actors}/picture-front-observe.h"\n#include "{actors}/picture-front-real.h"\n'+entry)
    begin = 'static void video_refresh(void *opaque, double *remaining_time)\n{\n    VideoState *is = opaque;'
    insert(begin, begin+'\n    front_begin(is);')
    clear = '    is->force_refresh = 0;\n    if (show_status)'
    insert(clear, '    front_state(is);\n'+clear)
    poll = '        refresh_loop_wait_event(cur_stream, &event);'
    insert(poll, '        front_state(cur_stream);\n'+poll)
    insert('static void frame_queue_next(FrameQueue *f)\n{','static void front_native_next(FrameQueue *f)\n{')
    anchor = '/* return the number of undisplayed frames in the queue */'
    insert(anchor, 'static void frame_queue_next(FrameQueue *f)\n{\n    front_before_next(f);\n    front_native_next(f);\n    front_after_next(f);\n}\n\n'+anchor)
    end = text.index('\n}',text.index('static void frame_queue_destroy(FrameQueue *f)'))
    text = text[:end]+'\n    front_after_destroy(f);'+text[end:]
    stamp = 'static void update_video_pts(VideoState *is, double pts, int serial)\n{'
    insert(stamp,stamp+'\n    front_stamp(pts, serial);\n    front_live_clock(pts, serial);')
    insert('int main(int argc, char **argv)','static int front_original_main(int argc, char **argv)')
    return text+f'\n#include "{actors}/picture-front-actor.h"\n'
