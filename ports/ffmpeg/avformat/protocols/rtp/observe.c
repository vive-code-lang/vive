/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise FFmpeg's registered transport and the packet API independently. */
#include <stdio.h>
#include <stdlib.h>
#include <poll.h>
#include <string.h>
#include "libavformat/network.h"
#include "libavformat/rtpproto.h"
#include "libavformat/srtp.h"
#include "libavformat/url.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

#define CAP 10000
static void hex(const uint8_t *p, int n)
{
    for (int i = 0; i < n; ++i)
        printf("%02x", p[i]);
}
static int unhex(const char *text, uint8_t *p)
{
    int n = 0;
    unsigned int value;
    while (text[0] && text[1] && n < CAP && sscanf(text, "%2x", &value) == 1) {
        p[n++] = value;
        text += 2;
    }
    return n;
}
static int crypt_session(void)
{
    SRTPContext s = { 0 };
    uint8_t in[CAP], out[CAP];
    char line[2 * CAP + 200], suite[100], key[200];
    while (fgets(line, sizeof(line), stdin)) {
        line[strcspn(line, "\r\n")] = 0;
        if (line[0] == 'k') {
            if (sscanf(line + 1, "%99s %199s", suite, key) != 2)
                return 1;
            int status = ff_srtp_set_crypto(&s, suite, key);
            printf("key %d %d %d %d", status, s.rtp_hmac_size, s.rtcp_hmac_size, !!s.aes);
            if (status == 0) {
                printf(" "); hex(s.rtp_key, 16); printf(" "); hex(s.rtp_auth, 20);
                printf(" "); hex(s.rtp_salt, 14); printf(" "); hex(s.rtcp_key, 16);
                printf(" "); hex(s.rtcp_auth, 20); printf(" "); hex(s.rtcp_salt, 14);
            }
        } else if (line[0] == 's') {
            char *pkt = strchr(line, ' ') + 1;
            int cap = atoi(line + 1), len = unhex(pkt, in);
            memset(out, 0xa5, sizeof(out));
            int n = ff_srtp_encrypt(&s, in, len, out, cap);
            printf("seal %d ", n);
            hex(out, n > 0 ? n : len);
        } else if (line[0] == 'd') {
            int len = unhex(line + 1, in), size = len;
            int result = ff_srtp_decrypt(&s, in, &size);
            printf("open %d %d ", result, size);
            hex(in, len);
        } else if (line[0] == 'z') {
            ff_srtp_free(&s);
            memset(&s, 0, sizeof(s));
            printf("reset");
        } else break;
        printf(" %d %d %u %u\n", s.seq_initialized, s.seq_largest, s.roc, s.rtcp_index);
    }
    ff_srtp_free(&s);
    return 0;
}

static int interrupt_requested(void *flag) { return *(int *)flag; }

static int socket_port(int fd)
{
    struct sockaddr_storage address;
    socklen_t len = sizeof(address);
    char service[16];
    if (getsockname(fd, (struct sockaddr *)&address, &len) < 0 ||
        getnameinfo((const struct sockaddr *)&address, len, NULL, 0, service, sizeof(service), NI_NUMERICSERV))
        return -1;
    return atoi(service);
}
int main(int argc, char **argv)
{
    setvbuf(stdout, NULL, _IOLBF, 0);
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 2 && !strcmp(argv[1], "crypto"))
        return crypt_session();
    URLContext *h = NULL;
    AVDictionary *opts = NULL;
    int stop = 0;
    AVIOInterruptCB interrupt = { interrupt_requested, &stop };
    int flags = strchr(argv[1], 'r') ? AVIO_FLAG_READ : 0;
    if (strchr(argv[1], 'w')) flags |= AVIO_FLAG_WRITE;
    if (strchr(argv[1], 'n')) flags |= AVIO_FLAG_NONBLOCK;
    for (int i = 3; i < argc; ++i) {
        char *eq = strchr(argv[i], '=');
        *eq = 0;
        av_dict_set(&opts, argv[i], eq + 1, 0);
    }
    int status = ffurl_open_whitelist(&h, argv[2], flags, &interrupt, &opts, NULL, NULL, NULL);
    av_dict_free(&opts);
    if (status < 0) {
        printf("open %d\n", status);
        return 0;
    }
    int *fds = NULL, count = 0;
    int handles = ffurl_get_multi_file_handle(h, &fds, &count);
    if (handles != 0 || count != 2) return 2;
    printf("open 0 %d %d %d %d %d\n", socket_port(fds[0]), socket_port(fds[1]),
           h->max_packet_size, h->is_streamed, ffurl_get_file_handle(h) == fds[0]);
    struct pollfd pending[2] = {{ fds[0], POLLIN, 0 }, { fds[1], POLLIN, 0 }};
    av_free(fds);
    char line[2 * CAP + 200];
    uint8_t buf[CAP];
    while (fgets(line, sizeof(line), stdin)) {
        line[strcspn(line, "\r\n")] = 0;
        if (line[0] == 'p') {
            poll(pending, 2, 0);
            printf("ready %d\n", !!(pending[0].revents & POLLIN) | (!!(pending[1].revents & POLLIN) << 1));
        } else if (line[0] == 'r') {
            int n = h->prot->url_read(h, buf, atoi(line + 1));
            printf("read %d ", n);
            hex(buf, n);
            putchar('\n');
        } else if (line[0] == 'w') {
            int len = unhex(line + 1, buf);
            printf("write %d\n", h->prot->url_write(h, buf, len));
        } else if (line[0] == 'u') {
            printf("remote %d\n", ff_rtp_set_remote_url(h, line + 1));
        } else if (line[0] == 'i') {
            stop = 1;
            printf("interrupt\n");
        } else if (line[0] == 's') {
            printf("seek %lld\n", (long long)ffurl_seek(h, 0, SEEK_SET));
        } else break;
    }
    printf("close %d\n", ffurl_closep(&h));
    return 0;
}
