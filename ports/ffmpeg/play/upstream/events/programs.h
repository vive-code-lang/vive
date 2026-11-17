/* Test the real FFplay event loop and AVProgram lookup on a constructed
 * demuxer. Only the winner's decoder open/close and process exit are observed. */
#include <setjmp.h>
static jmp_buf channel_quit;
static int channel_closed,channel_opened;
static void channel_close(VideoState *unused,int index) { channel_closed=index; }
static int channel_open(VideoState *unused,int index) { channel_opened=index; return 0; }
static void channel_exit(VideoState *unused) { longjmp(channel_quit,1); }
#define stream_component_close channel_close
#define stream_component_open channel_open
#define do_exit channel_exit
