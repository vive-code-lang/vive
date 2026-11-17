/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <unistd.h>
int original_command_main(int, char **);
#define main original_command_main
#define fg_send_command record_filter_command
#include FFTOOLS_FIXTURE_UNIT
#undef main
#undef fg_send_command

static int commands, all_count;
void record_filter_command(FilterGraph *graph, double time, const char *target,
                           const char *command, const char *argument, int all)
{
    printf("graph %d, %.3f, [%s] [%s] [%s], all=%d\n", graph->index, time, target, command, argument, all);
    commands++;
    all_count += all;
}

int main(void)
{
    static const char keys[] = "?+-cvolume@vol -1 volume 0.25 now\nCall 0.75 change\rcmissing -1\nq";
    int fds[2];
    if (pipe(fds) || write(fds[1], keys, sizeof(keys)-1) != sizeof(keys)-1 || dup2(fds[0], 0) < 0)
        return 1;
    close(fds[0]);
    close(fds[1]);

    FilterGraph simple = { .index = 3 }, complex_a = { .index = 5 }, complex_b = { .index = 7 };
    OutputFile file = { .index = 0 };
    OutputStream direct = { .file = &file, .index = 0 };
    OutputStream filtered = { .file = &file, .index = 1, .fg_simple = &simple };
    file.streams = (OutputStream *[]){ &direct, &filtered };
    file.nb_streams = 2;
    output_files = (OutputFile *[]){ &file };
    nb_output_files = 1;
    filtergraphs = (FilterGraph *[]){ &complex_a, &complex_b };
    nb_filtergraphs = 2;
    av_log_set_level(AV_LOG_DEBUG);

    int quit = 0;
    int64_t times[] = { 99999, 100000, 150000, 200000, 299999, 300000,
                        399999, 400000, 499999, 500000, 600000, 700000, 800000 };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(times); i++) {
        int status = check_keyboard_interaction(times[i]);
        printf("time %"PRId64" level %d status %d commands %d\n", times[i], av_log_get_level(), status, commands);
        if (status == AVERROR_EXIT)
            ++quit;
    }
    return !(quit == 1 && commands == 6 && all_count == 3);
}
