vbs_probe := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
vbs_entry := sao_copy_ctb_to_hv sao_filter deblock_bs deblock_vertical deblock_horizontal alf_copy_ctu_to_hv alf_filter lmcs_filter
vbs_rename := $(foreach f,$(vbs_entry),-Dff_vvc_$(f)=stock_ff_vvc_$(f))

vvc-deblock-strength-probe: $(vbs_probe) $(dir $(vbs_probe))planes.h $(STOCK_SOURCE)/libavcodec/vvc/dsp.c $(STOCK_SOURCE)/libavcodec/vvc/filter.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(vbs_rename) -c "$(STOCK_SOURCE)/libavcodec/vvc/filter.c" -o vvc-deblock-strength-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" -Dff_vvc_dsp_init=stock_ff_vvc_dsp_init -c "$(STOCK_SOURCE)/libavcodec/vvc/dsp.c" -o vvc-deblock-stock-dsp.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vvc-deblock-strength-probe.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-deblock-strength-stock.o vvc-deblock-stock-dsp.o vvc-deblock-strength-probe.o $(FF_EXTRALIBS))
