from fftools.command_package import command_package


package = command_package("scheduler", "ffmpeg_sched", {
    "connections": (
        "ffmpeg_sched_connect",
        "ffmpeg_sched_cleanup",
        "ffmpeg_sched_finish_mux",
        "ffmpeg_sched_heartbeat",
    ),
    "encoder": (
        "ffmpeg_sched_send_encoder",
    ),
    "lifecycle": (
        "ffmpeg_sched_start",
        "ffmpeg_sched_stop",
        "ffmpeg_sched_wait",
        "ffmpeg_sched_task_start",
        "ffmpeg_sched_task_stop",
        "ffmpeg_sched_thread",
    ),
    "mux": (
        "ffmpeg_sched_mux_start",
        "ffmpeg_sched_mux_init",
        "ffmpeg_sched_mux_ready",
        "ffmpeg_sched_sdp_filename",
    ),
    "packet": (
        "ffmpeg_sched_deliver",
        "ffmpeg_sched_fanout",
        "ffmpeg_sched_send_mux",
    ),
    "registration": (
        "ffmpeg_sched_alloc",
        "ffmpeg_sched_add",
        "ffmpeg_sched_add_port",
        "ffmpeg_sched_add_sync",
        "ffmpeg_sched_sync_encoder",
        "ffmpeg_sched_add_heartbeat",
        "ffmpeg_sched_queue",
    ),
    "release": (
        "ffmpeg_sched_free",
        "ffmpeg_sched_check_graph",
        "ffmpeg_sched_new_waiter",
        "ffmpeg_sched_remove_filter",
    ),
    "scheduler": (
        "ffmpeg_sched_trailing",
        "ffmpeg_sched_acyclic",
        "ffmpeg_sched_unchoke",
        "ffmpeg_sched_choke_demux",
        "ffmpeg_sched_update",
    ),
    "streams": (
        "ffmpeg_sched_waiter",
        "ffmpeg_sched_set_waiter",
        "ffmpeg_sched_choke_filter",
        "ffmpeg_sched_demux_send",
        "ffmpeg_sched_flush",
        "ffmpeg_sched_decoder_receive",
        "ffmpeg_sched_filter_finish",
        "ffmpeg_sched_filter_push",
        "ffmpeg_sched_filter_receive",
        "ffmpeg_sched_filter_route",
    ),
})
