/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/rtmp.h"
#include "libavformat/rtmpcrypt.h"
#include "libavformat/rtmpdh.h"
#include "libavformat/url.h"
#include "libavutil/dict.h"
#include "libavutil/hmac.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static void print_bytes(const uint8_t *buf, size_t n)
{
    for (size_t i = 0; i < n; ++i) printf("%02x", buf[i]);
}
static int unhex(const char *s, uint8_t *buf, int size)
{
    for (int i = 0; i < size; ++i) {
        unsigned x;
        if (sscanf(s + 2 * i, "%2x", &x) != 1) return -1;
        buf[i] = x;
    }
    return 0;
}
static int digests(void)
{
    uint8_t data[96], key[25], out[32], sig[32];
    for (int i = 0; i < sizeof(data); ++i) data[i] = 17*i + 31;
    for (int i = 0; i < sizeof(key); ++i) key[i] = 200 - 2*i;
    uint8_t signed_packet[sizeof(data)];
    memcpy(signed_packet, data, sizeof(data));
    int alias_status = ff_rtmp_calc_digest(signed_packet, sizeof(data), 17, key, sizeof(key), signed_packet + 17);
    printf("alias 17 %d ", alias_status); print_bytes(signed_packet + 17, 32); putchar('\n');
    const int gaps[] = {-1, 0, 1, 17, 32, 64};
    for (int k = 0; k < 6; ++k) {
        int r = ff_rtmp_calc_digest(data, sizeof(data), gaps[k], key, sizeof(key), out);
        printf("digest %d %d ", gaps[k], r); print_bytes(out, 32); putchar('\n');
    }
    for (int i = 0; i < 5; ++i)
        printf("position %d %d\n", i, ff_rtmp_calc_digest_pos(data, i*17, 23+i, i-3));
    for (int type = 6; type <= 10; ++type) {
        for (int offset = 0; offset < 15; ++offset) {
            memcpy(sig, data, 32);
            ff_rtmpe_encrypt_sig(NULL, sig, data + offset, type);
            printf("signature %d %d ", type, offset); print_bytes(sig,32); putchar('\n');
        }
    }
    return 0;
}
static int dh_cases(void)
{
    FF_DH *me = ff_dh_init(1024);
    uint8_t pub[128], wide[129], secret[128], peer[129];
    char line[400];
    if (!me || ff_dh_generate_public_key(me) < 0 || ff_dh_write_public_key(me,pub,sizeof(pub)) < 0) return 2;
    ff_dh_write_public_key(me,wide,sizeof(wide));
    printf("public "); print_bytes(pub,128); printf(" "); print_bytes(wide,129); putchar('\n');
    int n;
    while (fgets(line,sizeof(line),stdin) && sscanf(line,"%d",&n) == 1) {
        char *encoded = strchr(line, ' ') + 1;
        int size = strcspn(encoded,"\r\n")/2;
        if (size > sizeof(peer) || n < 0 || n > sizeof(secret) || unhex(encoded,peer,size) < 0) return 3;
        memset(secret,0xa5,sizeof(secret));
        int ret = ff_dh_compute_shared_secret_key(me,peer,size,secret,n);
        printf("result %d ",ret);print_bytes(secret,sizeof(secret));putchar('\n');
    }
    ff_dh_free(me);
    return 0;
}
int main(int argc, char **argv)
{
    setvbuf(stdout, NULL, _IOLBF, 0);
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 1) return digests();
    if (!strcmp(argv[1],"dh")) return dh_cases();
    URLContext *h = NULL;
    AVDictionary *opts = NULL;
    uint8_t client[1536], server[1536], buf[4096];
    char line[9000];
    int scheme = atoi(argv[2]), tunneled = argc > 3 ? atoi(argv[3]) : 0;
    av_dict_set_int(&opts, "ffrtmpcrypt_tunneling", tunneled, 0);
    int status = ffurl_open_whitelist(&h, argv[1], AVIO_FLAG_READ_WRITE, NULL, &opts, NULL, NULL, NULL);
    av_dict_free(&opts);
    printf("open %d\n",status);
    if (status < 0) return 0;
    for(int i = 0;i < sizeof(client);++i) { client[i] = i*13+19; server[i] = i*17+5; }
    if (!fgets(line,sizeof(line),stdin)) return 3;
    int generated = ff_rtmpe_gen_pub_key(h, client);
    int local = ff_rtmp_calc_digest_pos(client,768,632,8);
    int remote = scheme ? ff_rtmp_calc_digest_pos(server,1532,632,772) : ff_rtmp_calc_digest_pos(server,768,632,8);
    printf("key %d ",generated); print_bytes(client+local,128); putchar('\n');
    while (fgets(line,sizeof(line),stdin)) {
        line[strcspn(line,"\r\n")] = 0;
        if (line[0] == 'k') {
            if (unhex(line+1,server+remote,128)) return 3;
            printf("secret %d\n",ff_rtmpe_compute_secret_key(h,server,client,scheme));
        } else if (line[0] == 'a') {
            printf("advance %d\n",ff_rtmpe_update_keystream(h));
        } else if (line[0] == 'w') {
            int n = strlen(line+1)/2;
            if (n > sizeof(buf) || unhex(line+1,buf,n)) return 3;
            status = h->prot->url_write(h,buf,n);
            printf("write %d ",status); print_bytes(buf,n); putchar('\n');
        } else if (line[0] == 'r') {
            status = h->prot->url_read(h,buf,atoi(line+1));
            printf("read %d ",status); if(status>0) print_bytes(buf,status); putchar('\n');
        } else break;
    }
    printf("close %d\n",ffurl_closep(&h));
    return 0;
}
