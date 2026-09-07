#!/usr/bin/env python3
"""Plot analytic SVI smiles and Breeden--Litzenberger candidate CDFs.

Requires numpy, scipy, matplotlib. T=1 year, forward and discount factor=1.
The certificate decisions are reproduced separately by paper_example.py.
"""
import json
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
import numpy as np
from scipy.special import ndtr

ROOT = Path(__file__).resolve().parents[1]


def curves(k, m):
    r = np.sqrt((k-m)**2+0.2**2)
    w = 0.1+0.5*r
    wp = 0.5*(k-m)/r
    wpp = 0.5*0.2**2/r**3
    v = np.sqrt(w)
    dm = -k/v-v/2
    dp = dm+v
    phi = np.exp(-dm**2/2)/np.sqrt(2*np.pi)
    call = ndtr(dp)-np.exp(k)*ndtr(dm)
    cdf = ndtr(-dm)+phi*wp/(2*v)
    g = (1-k*wp/(2*w))**2-wp**2/4*(1/w+1/4)+wpp/2
    return v, cdf, call, phi/v*g


def main():
    out = ROOT/'paper/figures'
    out.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({'font.family':'serif', 'font.size':9,
                         'axes.labelsize':9, 'axes.titlesize':10,
                         'legend.fontsize':8, 'axes.spines.top':False,
                         'axes.spines.right':False, 'pdf.fonttype':42})
    k = np.linspace(-2, 3, 2501)
    fig, axes = plt.subplots(1, 2, figsize=(6.5, 3.0))
    fig.subplots_adjust(left=.115, right=.985, bottom=.20, top=.85, wspace=.35)
    inset = axes[1].inset_axes([.55, .12, .42, .42])
    summary = {}
    for m, color, style, label in [(.5, '#245b78', '-', r'$m=1/2$: accepted'),
                                   (1., '#b44835', '--', r'$m=1$: rejected')]:
        v, cdf, _, _ = curves(k, m)
        axes[0].plot(k, v, color=color, ls=style, lw=1.7, label=label)
        axes[1].plot(k, cdf, color=color, ls=style, lw=1.7)
        kz = np.linspace(1.15, 2.3, 1201)
        fz = curves(kz, m)[1]
        inset.plot(kz, fz, color=color, ls=style, lw=1.3)
        if m == 1:
            inset.fill_between(kz, 1, fz, where=fz>1, color=color, alpha=.12)
        # Independent finite differences of call and CDF check the formulas.
        test = np.linspace(-1.5, 2.5, 81)
        eps = 1e-5
        _, f, _, dfdk = curves(test, m)
        plus, minus = curves(test+eps, m), curves(test-eps, m)
        call_error = np.max(abs(1+(plus[2]-minus[2])/(2*eps*np.exp(test))-f))
        density_error = np.max(abs((plus[1]-minus[1])/(2*eps)-dfdk))
        assert call_error < 1e-7 and density_error < 1e-7
        summary[str(m)] = dict(call_derivative_error=float(call_error),
                              cdf_derivative_error=float(density_error),
                              cdf_at_k_1_4=float(curves(np.array(1.4),m)[1]),
                              cdf_at_k_1_8=float(curves(np.array(1.8),m)[1]))
    axes[0].set(title='Implied-volatility smiles', ylabel='Implied volatility (T = 1 year)')
    axes[0].yaxis.set_major_formatter(PercentFormatter(1, decimals=0))
    fig.legend(*axes[0].get_legend_handles_labels(), frameon=False,
               loc='upper center', bbox_to_anchor=(.5,1.015), ncol=2)
    axes[1].set(title='Breeden–Litzenberger CDFs', ylabel=r"$F(e^k)=1+c'(e^k)$", ylim=(0,1.04))
    axes[1].axhline(1, color='.55', lw=.65, ls=':')
    for ax in axes:
        ax.set(xlim=(-2,3), xlabel=r'Log-forward moneyness $k$')
        ax.grid(axis='y', color='.9', lw=.5)
        ax.tick_params(labelsize=8)
    inset.set(xlim=(1.15,2.3), ylim=(.9975,1.001), title='Upper-tail detail')
    inset.title.set_fontsize(8)
    inset.set_xticks([1.2,1.7,2.2])
    inset.set_yticks([.998,1,1.001])
    inset.yaxis.set_major_formatter(PercentFormatter(1,decimals=1))
    inset.tick_params(labelsize=7, pad=1)
    inset.axhline(1, color='.4', lw=.65, ls=':')
    inset.grid(axis='y',color='.9',lw=.5)
    fig.savefig(out/'smiles-cdfs.pdf')
    fig.savefig(out/'smiles-cdfs.png',dpi=220)
    (ROOT/'paper/numerics/plot_checks.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))


if __name__ == '__main__':
    main()
