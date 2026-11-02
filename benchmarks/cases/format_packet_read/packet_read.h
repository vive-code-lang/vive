#pragma once
#include <stdint.h>
#include <stdbool.h>
#ifdef __cplusplus
extern "C" {
#endif
typedef struct {const uint8_t *data;uint64_t length,position;} PcmInput;
typedef struct {uint8_t *data;uint64_t size,flags,stream;} PcmPacket;
bool ff_vive_packet_read(uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool ff_vive_packet_publish(uint64_t,uint64_t,uint64_t);
#ifdef __cplusplus
}
#endif
