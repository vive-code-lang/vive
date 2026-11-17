rtp_legacy_dir := $(dir $(lastword $(MAKEFILE_LIST)))
rtp_legacy_src := $(rtp_legacy_dir)../rtp_h26x_encode/client.c

rtp-legacy-client: $(rtp_legacy_src) $(rtp_legacy_dir)encode.h $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DRTP_H26X_ENCODER_FIXTURES -I. -I"$(SRC_PATH)" -I"$(rtp_legacy_dir)" -c "$(rtp_legacy_src)" -o rtp-legacy-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) rtp-legacy-client.o $(FF_EXTRALIBS))
