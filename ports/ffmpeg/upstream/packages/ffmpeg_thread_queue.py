"""Checked bounded producer/consumer queue for ffmpeg worker threads."""
from fftools.command_package import command_package

package = command_package("thread_queue", "thread_queue", {"queue": ('ffmpeg_tq_alloc', 'ffmpeg_tq_free', 'ffmpeg_tq_send', 'ffmpeg_tq_receive', 'ffmpeg_tq_finish', 'ffmpeg_tq_choke')})
