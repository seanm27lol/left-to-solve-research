# An example for Nicolaescu’s Fourier inequality

Liviu Nicolaescu posed the question on MathOverflow in 2013 and derived its one-dimensional radial criterion. This note records a witness and proof worked out by Codex for Sean Mahdavian (@seanm27lol) on 29 November 2026. [Original question](https://mathoverflow.net/questions/129248/on-a-differential-inequality)

Choose a smooth bump \(b:\mathbb R\to[0,1]\) equal to one on \([-1,1]\) and supported on \([-2,2]\). Set \(w(s)=s^2 b(s)\). It is a nonnegative Schwartz function. On \(0<s<1\) it has derivative \(2s>0\), violating the first derivative condition for complete monotonicity.

Fix any integer \(m\ge1\). Write \(e_1\) for the first coordinate vector and set \(g(t)=V_m(t e_1)\), using Nicolaescu’s phase \(\exp(-i\,x\cdot\xi)\). Write
\[
h(x)=x_1^2 w(\|x\|^2/2),\qquad M=\int_{\mathbb R^m}h(x)\,dx.
\]
The integrand defining \(g\) and its first two frequency derivatives are dominated by integrable functions since the weight is smooth and compactly supported. Reflection in the first coordinate cancels the sine term. Consequently
\[
g''(t)=-\int_{\mathbb R^m}h(x)\cos(t x_1)\,dx,\qquad g''(0)=-M.
\]

For \(t>0\), take \(a=1/(1+t)\) and \(x=a e_1\). Then \(0<a<1\), \(0<ta<1\), and \(w(a^2/2)>0\). Both \(h(1-\cos(tx_1))\) and \(h(1+\cos(tx_1))\) are nonnegative everywhere and strictly positive on an open ball about this point. Their integrals are positive. Thus \(-M<g''(t)<M\) for every positive \(t\) and every positive dimension.

Finally \(g(t)=f_m(t^2/2)\) gives \(g''(0)=f_m'(0)\) and \(g''(t)=f_m'(r)+2r f_m''(r)\) with \(r=t^2/2\). This proves the required pair of strict inequalities for all \(r>0\).

The Fourier profile also takes a negative value already in dimension one. Otherwise its continuous Fourier transform would be everywhere nonnegative, positive at zero, and integrable by Schwartz decay. Fourier inversion at zero would give \(w(0)>0\), contradicting the construction.
