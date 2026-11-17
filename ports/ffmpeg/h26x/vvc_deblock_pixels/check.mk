vvd_probe_path := $(dir $(lastword $(MAKEFILE_LIST)))

vvc-deblock-client: $(vvd_probe_path)check.c $(vvd_probe_path)observe.c $(STOCK_SOURCE)/libavcodec/vvc/dsp.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" -Dff_vvc_dsp_init=stock_vvc_dsp_init -c "$(STOCK_SOURCE)/libavcodec/vvc/dsp.c" -o vvc-deblock-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -c "$(vvd_probe_path)observe.c" -o vvc-deblock-observe.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(vvd_probe_path)check.c" -o vvc-deblock-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-deblock-stock.o vvc-deblock-observe.o vvc-deblock-client.o $(FF_EXTRALIBS))

vvc-ladf-variant: $(vvd_probe_path)ladf.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vvc-ladf-variant.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-ladf-variant.o $(FF_EXTRALIBS))
