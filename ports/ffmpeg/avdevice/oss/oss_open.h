/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_oss.h>
static AVFormatContext *oss_format_context(uint64_t j) { return (void *)(uintptr_t)j; }
static OSSAudioData *oss_private(uint64_t j) { return oss_format_context(j)->priv_data; }

bool ff_vive_oss_open_fd(uint64_t j, uint64_t output, uint64_t name, uint64_t *fd)
{
    const char *path = (const char *)(uintptr_t)name;
    int ret = avpriv_open(path, output ? O_WRONLY : O_RDONLY);
    if (ret < 0) av_log(oss_format_context(j), AV_LOG_ERROR, "%s: %s\n", path, av_err2str(AVERROR(errno)));
    *fd = ret;
    return true;
}
bool ff_vive_oss_nonblock(uint64_t j, uint64_t fd, uint64_t name)
{
    if (fcntl((int)fd, F_SETFL, O_NONBLOCK) < 0)
        av_log(oss_format_context(j), AV_LOG_WARNING, "%s: Could not enable non block mode (%s)\n",
               (const char *)(uintptr_t)name, av_err2str(AVERROR(errno)));
    return true;
}
bool ff_vive_oss_initialize(uint64_t j)
{
    OSSAudioData *s = oss_private(j);
    const char *flip = getenv("AUDIO_FLIP_LEFT");
    if (flip && *flip == '1') s->flip_left = 1;
    s->frame_size = OSS_AUDIO_BLOCK_SIZE;
    return true;
}
bool ff_vive_oss_supported(uint64_t j, uint64_t fd, uint64_t *mask)
{
    int formats = 0;
    if (ioctl((int)fd, SNDCTL_DSP_GETFMTS, &formats) < 0) {
        av_log(oss_format_context(j), AV_LOG_WARNING, "SNDCTL_DSP_GETFMTS: %s\n", av_err2str(AVERROR(errno)));
        /* Older drivers can negotiate SETFMT without implementing GETFMTS. */
        formats = AFMT_S16_LE | AFMT_S16_BE;
    }
    *mask = !!(formats & AFMT_S16_LE) | (uint64_t)!!(formats & AFMT_S16_BE) << 1;
    return true;
}
bool ff_vive_oss_choose(uint64_t j, uint64_t endian)
{
    OSSAudioData *s = oss_private(j);
    s->codec_id = endian == 1 ? AV_CODEC_ID_PCM_S16LE : AV_CODEC_ID_PCM_S16BE;
    s->sample_size = 2;
    return true;
}
static int oss_control(uint64_t j, int fd, unsigned long cmd, int *value, const char *label)
{
    int ret = ioctl(fd, cmd, value);
    if (ret < 0) av_log(oss_format_context(j), AV_LOG_ERROR, "%s: %s\n", label, av_err2str(AVERROR(errno)));
    return ret >= 0;
}
bool ff_vive_oss_set_format(uint64_t j, uint64_t fd, uint64_t endian, uint64_t *ok)
{
    int value = endian == 1 ? AFMT_S16_LE : AFMT_S16_BE;
    *ok = oss_control(j, fd, SNDCTL_DSP_SETFMT, &value, "SNDCTL_DSP_SETFMT");
    return true;
}
bool ff_vive_oss_stereo(uint64_t j, uint64_t fd, uint64_t stereo, uint64_t *ok)
{
    int value = stereo;
    *ok = oss_control(j, fd, SNDCTL_DSP_STEREO, &value, "SNDCTL_DSP_STEREO");
    return true;
}
bool ff_vive_oss_params(uint64_t j, uint64_t *channels, uint64_t *rate)
{
    *channels = oss_private(j)->channels; *rate = oss_private(j)->sample_rate;
    return true;
}
bool ff_vive_oss_rate(uint64_t j, uint64_t fd, uint64_t rate, uint64_t *ok, uint64_t *actual)
{
    int value = rate;
    *ok = oss_control(j, fd, SNDCTL_DSP_SPEED, &value, "SNDCTL_DSP_SPEED");
    *actual = value;
    return true;
}
bool ff_vive_oss_unsupported(uint64_t j)
{
    av_log(oss_format_context(j), AV_LOG_ERROR, "Soundcard does not support 16 bit sample format\n");
    return true;
}
bool ff_vive_oss_commit(uint64_t j, uint64_t fd, uint64_t rate)
{
    oss_private(j)->fd = fd; oss_private(j)->sample_rate = rate;
    return true;
}
bool ff_vive_oss_close_fd(uint64_t fd) { close((int)fd); return true; }
bool ff_vive_oss_fd(uint64_t state, uint64_t *fd)
{
    *fd = ((OSSAudioData *)(uintptr_t)state)->fd;
    return true;
}
int ff_oss_audio_open(AVFormatContext *s, int output, const char *name)
{
    uint64_t result;
    return vive_oss_open((uintptr_t)s, output, (uintptr_t)name, HAVE_BIGENDIAN, AVERROR(EIO), &result)
        ? (int)(int64_t)result : AVERROR_BUG;
}
int ff_oss_audio_close(OSSAudioData *s)
{
    uint64_t result;
    return vive_oss_close((uintptr_t)s, &result) ? (int)(int64_t)result : AVERROR_BUG;
}
