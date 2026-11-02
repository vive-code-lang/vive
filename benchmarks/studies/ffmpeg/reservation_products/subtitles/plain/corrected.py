"""Independent native transaction using FFmpeg's original bounded text renderer."""
from pathlib import Path
import sys
source, target = map(Path, sys.argv[1:])
body = source.read_text()
before = '        ret = ff_ass_add_rect(sub, buf.str, text->readorder++, 0, NULL, NULL);'
after = '''        AVSubtitle staged = { 0 };
        if (!av_bprint_is_complete(&buf)) {
            ret = AVERROR(ENOMEM);
        } else {
            ret = ff_ass_add_rect(&staged, buf.str, text->readorder, 0, NULL, NULL);
            if (ret < 0) {
                avsubtitle_free(&staged);
            } else {
                sub->rects = staged.rects;
                sub->num_rects = staged.num_rects;
                text->readorder = (int32_t)((unsigned)text->readorder + 1);
            }
        }'''
assert body.count(before) == 1
target.write_text(body.replace(before,after))
