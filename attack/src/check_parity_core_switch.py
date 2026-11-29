"""Test prime/semiprime switching on the exact Wave 49 Fourier kernel."""
from collections import defaultdict
from cmath import exp
from math import ceil, gcd, isqrt, log, pi
import sys

from check_clipped_cofactor_rows import coefficients


def iroot(n, k):
    x = int(n**(1/k))
    while (x+1)**k <= n:
        x += 1
    while x**k > n:
        x -= 1
    return x


def classify(n, M):
    least = list(range(2*M+1))
    for p in range(2, isqrt(2*M)+1):
        if least[p] == p:
            for i in range(p*p, 2*M+1, p):
                if least[i] == i:
                    least[i] = p
    primes, semis = [], {}
    for m in range(M+1, 2*M+1):
        r = least[m]
        if r == m:
            primes.append(m)
        elif (r != m//r and least[m//r] == m//r and
              r**640 >= n**141 and r**10 <= n**3):
            semis[m] = r
    return primes, semis


def experiment(n):
    H, M = iroot(n,5), iroot(n**3,5)
    primes, semis = classify(n,M)
    prime_set = set(primes)
    models = coefficients(2*M)
    logs = {m:log(m) for m in [*primes,*semis]}
    # Class order is PP, PS, SP. The first coordinate is the modulus.
    totals = [[0.0]*3 for _ in range(H)]
    symmetric_models = [0.0]*3
    quadratic_models = [0.0]*3
    anchored_nonreal = [0.0]*3
    anchored_unit = [0.0]*3
    anchored_models = [0.0]*3
    anchor_weights = [0.0]*3
    diagonal_energy = [0.0]*3
    pooled = {R: defaultdict(lambda: [0.0,0.0]) for R in {1,H,2*H,H*ceil(log(2*H))}}
    fine = H*ceil(log(2*H))
    exchange = [0.0]*3
    eligible = neg_match = centered_match = center_possible = 0
    dilations = overlap = 0
    active_q = 0
    transport = {R: [0.0]*5 for R in (1,H)}
    match_residual = [0.0]*3
    match_mass = [0.0]*3
    spotchecks = 0
    for q in [*primes, *semis]:
        bins = {R: defaultdict(lambda: [0.0,0.0,0,0]) for R in (1,H)}
        prime_q = q in prime_set
        if prime_q and n % q != 0:
            active_q += 1
            freqs = {h % q for h in range(-H,H+1) if h}
            for r in set(semis.values()):
                dilations += 1
                overlap += len(freqs & {r*h % q for h in freqs})
        roots = [exp(2j*pi*j/q) for j in range(q)]
        geometry = [2/(q*(1-roots[-h])) for h in range(1,H+1)]
        if prime_q and n%q:
            chi = [0]+[-1]*(q-1)
            for j in range(1,q):
                chi[(j*j)%q] = 1
            gauss = q**0.5 * (1 if q%4==1 else 1j)
            assert abs(gauss - sum(chi[j]*roots[j] for j in range(1,q))) < 1e-7
            projection = [gauss*chi[n%q]*chi[h]/(q-1) for h in range(1,H+1)]
        for m in ([*primes,*semis] if prime_q else primes):
            if gcd(m,q) != 1:
                continue
            a = n*pow(m,-1,q) % q
            L = (n+m-1)//m
            if prime_q and n%q:
                center = (2*a-L+1)%(2*q)
                folded = min(center,2*q-center)
                for R,cells in bins.items():
                    index = ((folded*H*R)//q, (L*H*R)//q)
                    slot = cells[index]
                    kind = 0 if m in prime_set else 1
                    slot[kind] += logs[m]*logs[q]
                    slot[kind+2] += 1
            group = (0 if m in prime_set else 1) if prime_q else 2
            folded = min((2*a-L+1)%(2*q),(L-1-2*a)%(2*q))
            for R,cells in pooled.items():
                N = H*R
                # Folded angle has endpoints 0 and 1; include 1 in the last bin.
                cell = (L*N//q,min(N-1,folded*N//q))
                cells[cell][int(group!=0)] += logs[q]*logs[m]
                if R == fine:
                    swap_a = ((n-a*m)//q)%m
                    assert (q*swap_a-n)%m==0
                    swap_L = (n+q-1)//q
                    swap_v = min((2*swap_a-swap_L+1)%(2*m),(swap_L-1-2*swap_a)%(2*m))
                    swap_cell = (swap_L*N//m,min(N-1,swap_v*N//m))
                    covariance = (int(cell==swap_cell)-int(cell[0]==swap_cell[0])/N)*(logs[m]*logs[q])**2
                    exchange[0] += covariance
                    exchange[1 if group else 2] += 4*covariance
            y = roots[a]
            z = roots[(a-L)%q]
            yh = zh = 1
            scalar = 0.0
            principal = quadratic = 0.0
            endpoint = 1
            step = roots[-(L%q)]
            for i, factor in enumerate(geometry):
                yh *= y
                zh *= z
                v = ((yh-zh)*factor).real
                if spotchecks < 14:
                    h = i+1
                    direct = 2*sum(roots[((a-j)*h)%q].real for j in range(L))/q
                    assert abs(v-direct) < 1e-10
                    spotchecks += 1
                if prime_q and n%q:
                    endpoint *= step
                    sharp = factor*(1-endpoint)
                    principal -= sharp.real/(q-1)
                    quadratic += (sharp*projection[i]*chi[m%q]).real
                totals[i][group] += v*logs[m]*logs[q]
                scalar += v
            wg = logs[m]*logs[q]
            diagonal_energy[0] += wg**2
            diagonal_energy[1 if group else 2] += 4*wg**2
            for i, w in enumerate(models):
                symmetric_models[i] += wg*w[q]*w[m]*scalar
                if prime_q:
                    anchored_models[i] += wg*w[m]*scalar
                    anchor_weights[i] += wg*abs(w[m])
                    if n%q:
                        anchored_unit[i] += wg*w[m]*scalar
                        quadratic_models[i] += wg*w[m]*quadratic
                        anchored_nonreal[i] += wg*w[m]*(scalar-principal-quadratic)
            if prime_q and n%q and m in prime_set:
                eligible += 1
                neg_match += (2*q-m in semis)
                target = (L-1-a)%q
                if target:
                    # Unique potential opposite-parity partner in an interval shorter than q.
                    s = M+1 + (n*pow(target,-1,q)-M-1)%q
                    if s <= 2*M:
                        center_possible += 1
                    if s in semis and (n+s-1)//s == L:
                        centered_match += 1
                        assert (L-1-n*pow(s,-1,q)-a)%q == 0
                        for i,w in enumerate(models):
                            left, right = w[m]*logs[m], w[s]*logs[s]
                            match_residual[i] += logs[q]*abs(left+right)
                            match_mass[i] += logs[q]*(abs(left)+abs(right))
        for R,cells in bins.items():
            for pw,sw,np,ns in cells.values():
                # Residual variation for signed μ and the two disjoint anchored controls.
                # The final two columns count prime entries with any same-cell partner, and all primes.
                for i,v in enumerate((abs(sw-pw),2*sw,2*pw,np if ns else 0,np)):
                    transport[R][i] += v
    pp, ps, sp = map(sum,zip(*totals))
    assert abs(symmetric_models[0]-(pp-ps-sp)) < 1e-6*max(n,1)
    assert abs(symmetric_models[1]) < 1e-10
    assert abs(symmetric_models[2]-4*pp) < 1e-6*max(n,1)
    assert abs(anchored_models[0]-(ps-pp)) < 1e-6*max(n,1)
    assert abs(anchored_models[1]-2*ps) < 1e-6*max(n,1)
    assert abs(anchored_models[2]-2*pp) < 1e-6*max(n,1)
    assert all(v>0 for v in anchor_weights)
    # Total active mass is comparable across models only after normalization.
    normalized = [v/w for v,w in zip(anchored_models,anchor_weights)]
    pooled_variation = {}
    pooled_energy = {}
    for R, cells in pooled.items():
        N = H*R
        by_length = defaultdict(list)
        for (length,angle), (ppw,mixed) in cells.items():
            by_length[length].append((ppw-mixed,2*mixed,2*ppw))
        variation = [0.0]*3
        energy = [0.0]*3
        for layer in by_length.values():
            for i,values in enumerate(zip(*layer)):
                mean = sum(values)/N
                missing = N-len(values)
                variation[i] += sum(abs(v-mean) for v in values) + missing*abs(mean)
                energy[i] += sum((v-mean)**2 for v in values) + missing*mean**2
        pooled_variation[R] = [v/n for v in variation]
        pooled_energy[R] = [v for v in energy]
    top = list(map(sum,zip(*totals[H//2:])))
    return dict(n=n,M=M,H=H,P=len(primes),S=len(semis),groups=[pp/n,ps/n,sp/n],
                top=[x/n for x in top],two_sided=[v/n for v in symmetric_models],
                anchored=normalized,neg=(neg_match,eligible),
                reflected=(centered_match,center_possible,eligible),
                matched_residual=[x/y if y else None for x,y in zip(match_residual,match_mass)],
                dilated=(overlap,dilations),active_moduli=active_q,
                quad=[v/n for v in quadratic_models], prime_unit=[v/n for v in anchored_unit],
                nonreal=[v/n for v in anchored_nonreal], pooled=pooled_variation, pooled_energy=pooled_energy, diagonal=diagonal_energy, exchange=exchange, transport={R:[v[0]/((v[1]+v[2])/2),v[3]/v[4]] for R,v in transport.items()})


if __name__=='__main__':
    import json
    values = [int(s) for s in sys.argv[1:]] or [2048,4096,8192,12000,24000,65536,100000,262144,524288,750002,1048576]
    for n in values:
        print(json.dumps(experiment(n)),flush=True)
