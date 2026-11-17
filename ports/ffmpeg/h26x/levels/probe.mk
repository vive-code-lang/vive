levels_probe_src := $(dir $(lastword $(MAKEFILE_LIST)))probe.c

h26x-levels-client: $(levels_probe_src) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -Dff_h264_guess_level=stock_avc -c "$(LEVELS_STOCK_SRC)/libavcodec/h264_levels.c" -o h26x-avc-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -Dff_h265_get_profile=stock_profile -Dff_h265_guess_level=stock_hevc -c "$(LEVELS_STOCK_SRC)/libavcodec/h265_profile_level.c" -o h26x-hevc-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(levels_probe_src)" -o h26x-levels-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) h26x-levels-client.o h26x-avc-stock.o h26x-hevc-stock.o $(FF_EXTRALIBS))
